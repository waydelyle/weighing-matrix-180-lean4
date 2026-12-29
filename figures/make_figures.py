#!/usr/bin/env python3
"""Generate publication figures directly from certificates_180.json and matrices/.

Dependencies: numpy, matplotlib, pillow.
Run from repository root:
    python3 figures/make_figures.py
"""
import collections
import hashlib
import io
import itertools
import json
import os
from pathlib import Path

for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(_k, "4")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle
import numpy as np
from PIL import Image

OUT = Path(__file__).resolve().parent
REPO = OUT.parent

BLACK, ORANGE, SKY, GREEN, YELLOW, BLUE, VERM, PURPLE = (
    "#000000", "#E69F00", "#56B4E9", "#009E73", "#F0E442", "#0072B2", "#D55E00", "#CC79A7"
)
INK, MUTED, RULE = "#1a1a1a", "#555555", "#c8c8c8"
SKY_TINT = "#D3EAF8"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 8,
    "axes.unicode_minus": False,
    "text.color": INK,
    "axes.labelcolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "axes.edgecolor": "#888888",
    "axes.linewidth": 0.6,
    "hatch.linewidth": 0.7,
    "figure.facecolor": "white",
    "savefig.facecolor": "white",
})

FRONTIER = (167, 168, 173, 175, 176, 177)
NOVEL = (167, 168, 173, 176)
CLASSICAL = (175, 177)
DUAL = (167, 168)

FAMILIES = [
    ("product_gs", "Goethals-Seidel, product group C3 x C3 x C5", SKY_TINT, ""),
    ("cyclic_gs", "Goethals-Seidel, cyclic group C45", SKY, "////"),
    ("od_plugin", "Weighted orthogonal design plug-in", ORANGE, "\\\\\\\\"),
    ("zero", "Zero matrix", "#ffffff", "xxxx"),
    ("kronecker", "Kronecker W(2,2) x W(90,89), Paley 89", PURPLE, "||||"),
    ("conference", "Paley conference matrix, q = 179", YELLOW, "...."),
    ("hadamard", "Paley Hadamard matrix, q = 179", GREEN, "----"),
]
FAMILY_COUNT = dict(product_gs=174, cyclic_gs=1, od_plugin=2, zero=1, kronecker=1, conference=1, hadamard=1)

CLASSES = [
    ("perreault_classical", "Perreault Table 3, classical", "#8c8c8c", "", 97),
    ("perreault_gs", "Perreault Table 3, Goethals-Seidel", "#d0d0d0", "////", 8),
    ("nakanoh", "Prior nakanoh certificates", "#333333", "", 19),
    ("prior_candidates", "Prior order-180 candidates *", BLUE, "", 42),
    ("prior_elementary", "Prior elementary (5) / reclass. (w = 92)", "#9CC8E3", "\\\\\\\\", 6),
    ("prior_held", "Prior held for order-90 2k doubling", "#E4F0F8", "....", 3),
    ("frontier_novelty", "New frontier novelty candidates", VERM, "", 4),
    ("frontier_classical", "Classical Wallis / Baumert-Hall closures", "#F6CDB2", "////", 2),
]

BLOCKS = [(BLUE, ""), (ORANGE, "////"), (GREEN, "...."), (PURPLE, "\\\\\\\\")]
SIGN = {"-": -1, "0": 0, "+": 1}
DIMS = {"C3xC3xC5": (3, 3, 5), "C9xC5": (9, 5), "C45": (45,)}


def ranges(ws):
    out = []
    for _, g in itertools.groupby(enumerate(sorted(ws)), lambda t: t[1] - t[0]):
        g = [w for _, w in g]
        out += [f"{g[0]} to {g[-1]}"] if len(g) > 2 else list(map(str, g))
    return ", ".join(out)


def paf(seq, dims):
    x = np.array([SIGN[c] for c in seq]).reshape(dims)
    lags = [
        h for h in itertools.product(*map(range, dims))
        if any(h) and h <= tuple(-a % m for a, m in zip(h, dims))
    ]
    return lags, [int((x * np.roll(x, [-a for a in h], range(len(dims)))).sum()) for h in lags]


def analyse(rec):
    od = rec.get("od_first_rows")
    s = [sum(abs(e) == i for row in od for e in row) for i in (1, 2, 3, 4)] if od else [1] * 4
    dims = (len(rec["blocks"][0]),) if od else DIMS[rec["group"]]
    pafs = [paf(b, dims) for b in rec["blocks"]]
    z = [b.count("0") for b in rec["blocks"]]
    P = np.array([[si * v for v in p[1]] for si, p in zip(s, pafs)])
    if P.sum(0).any() or sum(a * b for a, b in zip(s, z)) != 180 - rec["w"]:
        raise ValueError(f"identity fails at w = {rec['w']}")
    return s, z, dims, pafs[0][0], P


def read_mat(path):
    raw = path.read_bytes()
    M = np.array([[SIGN[c] for c in line] for line in raw.decode("ascii").split()], dtype=np.int64)
    return M, hashlib.sha256(raw).hexdigest()


def rank2(M):
    rows, r = [int("".join(map(str, row)), 2) for row in M % 2], 0
    while rows:
        p = rows.pop()
        if p:
            r += 1
            low = p & -p
            rows = [x ^ p if x & low else x for x in rows]
    return r


def zero_overlap(M):
    Z = (M == 0).astype(np.int64)
    G = Z @ Z.T
    hist = collections.Counter(G[np.triu_indices(180, 1)].tolist())
    prof = {tuple(sorted(collections.Counter(np.delete(G[i], i).tolist()).items())) for i in range(180)}
    left, comps = set(range(180)), []
    while left:
        todo, seen = [left.pop()], 1
        while todo:
            i = todo.pop()
            new = [j for j in left if G[i, j]]
            left.difference_update(new)
            todo += new
            seen += len(new)
        comps.append(seen)
    return hist, len(prof), sorted(comps)


def save(fig, stem, dpi=150, max_bytes=150_000):
    fig.canvas.draw()
    rend, box = fig.canvas.get_renderer(), fig.bbox
    for t in fig.findobj(matplotlib.text.Text):
        if t.get_visible() and t.get_text().strip():
            b = t.get_window_extent(rend)
            if b.x0 < -1 or b.y0 < -1 or b.x1 > box.x1 + 1 or b.y1 > box.y1 + 1:
                raise RuntimeError(f"{stem}: clipped text {t.get_text()!r}")

    out_path = OUT / f"{stem}.png"
    for try_dpi in (dpi, 135, 120):
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=try_dpi)
        buf.seek(0)
        img = Image.open(buf).convert("RGB")
        pal = img.quantize(colors=96, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
        out_buf = io.BytesIO()
        pal.save(out_buf, format="PNG", optimize=True)
        data = out_buf.getvalue()
        if len(data) <= max_bytes:
            out_path.write_bytes(data)
            plt.close(fig)
            print(f"Wrote {out_path.name}: {len(data):,} bytes ({img.size[0]}x{img.size[1]} px, dpi={try_dpi})")
            return
    raise RuntimeError(f"{stem}.png exceeded {max_bytes} bytes")


def head(fig, title, sub, x=0.035):
    h = fig.get_figheight()
    fig.text(x, 1 - 0.20 / h, title, fontsize=13, fontweight="bold", va="top")
    fig.text(x, 1 - 0.50 / h, sub, fontsize=8.5, color=MUTED, va="top")


def swatch(ax, x, y, w, h, fill, hatch, edge="#666666"):
    ax.add_patch(Rectangle((x, y), w, h, facecolor=fill, hatch=hatch, edgecolor=edge, linewidth=0.5))


def text_on(fill):
    r, g, b = (int(fill[i:i + 2], 16) for i in (1, 3, 5))
    return "white" if 0.299 * r + 0.587 * g + 0.114 * b < 125 else INK


def star(ax, x, y, s=70):
    ax.scatter([x], [y], marker="*", s=s, color=VERM, edgecolor="white", linewidth=0.5, zorder=6)


def diamond(ax, x, y, s=26):
    ax.scatter([x], [y], marker="D", s=s, color="white", edgecolor=VERM, linewidth=1.4, zorder=6)


def blank(fig, rect, xlim, ylim):
    ax = fig.add_axes(rect)
    ax.set_xlim(*xlim)
    ax.set_ylim(*ylim)
    ax.axis("off")
    return ax


def compute_all_data():
    cert = json.loads((REPO / "certificates_180.json").read_text(encoding="utf-8"))
    fixed = dict(zero="zero", product89="kronecker", conference179="conference", hadamard179="hadamard")

    groups = {k: [] for k, *_ in CLASSES}
    cells = []
    fam_counts = collections.Counter()

    for r in cert["primary"]:
        w = r["w"]
        if "blocks" in r:
            analyse(r)
            fam = "od_plugin" if "od_first_rows" in r else {"C3xC3xC5": "product_gs", "C45": "cyclic_gs"}[r["group"]]
        else:
            fam = fixed[r["method"]]
        fam_counts[fam] += 1

        hp = r["historical_partition"]
        if hp == "table3_classical":
            pcls = "perreault_classical"
        elif hp == "table3_GS":
            pcls = "perreault_gs"
        elif hp == "nakanoh":
            pcls = "nakanoh"
        elif hp in ("strictly_doubling_immune", "conditional_order90_2k_plus_2"):
            pcls = "prior_candidates"
        elif hp in ("elementary_products", "elementary_reclassified"):
            pcls = "prior_elementary"
        elif hp == "held_2k":
            pcls = "prior_held"
        elif hp == "frontier_closure":
            pcls = "frontier_novelty" if w in NOVEL else "frontier_classical"
        else:
            raise ValueError(f"unknown historical_partition: {hp}")
        groups[pcls].append(w)
        cells.append(dict(
            w=w, row=w // 20, col=w % 20, family=fam, provenance=pcls,
            table3_final_gap=int(w in FRONTIER),
            novelty_candidate=int(w in NOVEL),
            classical_closure=int(w in CLASSICAL),
            certified_witnesses=2 if w in DUAL else 1,
        ))

    assert fam_counts == FAMILY_COUNT
    for k, _, _, _, n in CLASSES:
        assert len(groups[k]) == n, f"{k}: got {len(groups[k])}, expected {n}"
    assert sum(len(v) for v in groups.values()) == 181

    recs = {("primary", r["w"]): r for r in cert["primary"]} | {("alternate", r["w"]): r for r in cert["alternate"]}
    front_specs = [
        ("primary", 167, "Coupled GS", "on C3 x C3 x C5"),
        ("primary", 168, "Coupled GS", "on C3 x C3 x C5"),
        ("primary", 173, "Low-sym. GS", "on C3 x C3 x C5"),
        ("primary", 175, "OD(20;5,5,5,5)", "plug-in on C9"),
        ("primary", 176, "Low-sym. GS", "on C3 x C3 x C5"),
        ("primary", 177, "OD(12;3,3,3,3)", "plug-in on C15"),
        ("alternate", 167, "Cyclic GS", "on C45 = C9 x C5"),
        ("alternate", 168, "OD(12;1,1,2,8)", "plug-in on C15"),
    ]
    frontier_rows = []
    mats = {}
    for role, w, tlabel, glabel in front_specs:
        rec = recs[role, w]
        s, z, dims, lags, P = analyse(rec)
        mat_path = REPO / "matrices" / rec["matrix"]
        M, sha = read_mat(mat_path)
        assert sha == rec["matrix_sha256"]
        I = w * np.eye(180, dtype=np.int64)
        assert np.array_equal(M @ M.T, I) and np.array_equal(M.T @ M, I) and np.isin(M, (-1, 0, 1)).all()
        mats[role, w] = M
        frontier_rows.append(dict(
            role=role, w=w, tlabel=tlabel, glabel=glabel,
            s=s, z=z, dims=dims, lags=lags, P=P, sha=sha,
        ))

    ineq = {}
    for w in DUAL:
        for role in ("primary", "alternate"):
            M = mats[role, w]
            H, nprof, comps = zero_overlap(M)
            HT, nprofT, compsT = zero_overlap(M.T)
            assert (H, nprof, comps) == (HT, nprofT, compsT)
            assert sum(H.values()) == 16110
            ineq[role, w] = dict(hist=H, profiles=nprof, comps=comps, rank2=rank2(M))
        assert ineq["primary", w]["hist"] != ineq["alternate", w]["hist"]

    return cells, groups, frontier_rows, ineq


def fig_closure(cells, groups):
    W, H = 10.5, 10.2
    fig = plt.figure(figsize=(W, H))
    head(
        fig,
        "Order 180 Weighing Matrices: Complete 181-Weight Closure (w = 0..180)",
        "Each cell is one weight w with an explicit 180 x 180 witness. Fill gives the construction used for the primary witness.",
    )
    fig.text(0.035, 1 - 0.92 / H, "a   Construction family by weight", fontsize=10, fontweight="bold", va="top")
    ax = fig.add_axes([0.075, 1 - 5.55 / H, 0.895, 4.05 / H])
    style = {k: (f, h) for k, _, f, h in FAMILIES}
    for c in cells:
        x, y, (fill, hatch) = c["col"], c["row"], style[c["family"]]
        swatch(ax, x + 0.03, y + 0.04, 0.94, 0.92, fill, hatch, "white" if not hatch else "#777777")
        special = bool(c["table3_final_gap"])
        box = dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none") if hatch else None
        ax.text(
            x + (0.36 if special else 0.5), y + 0.5, str(c["w"]), ha="center", va="center",
            fontsize=8.5, fontweight="bold" if special or hatch else "normal", bbox=box, zorder=5,
        )
        if special:
            ax.add_patch(Rectangle((x + 0.04, y + 0.06), 0.92, 0.88, fill=False, edgecolor=BLACK, linewidth=2.4, zorder=4))
            (star if c["novelty_candidate"] else diamond)(ax, x + 0.80, y + 0.32)
        if c["certified_witnesses"] == 2:
            ax.scatter([x + 0.70, x + 0.83], [y + 0.71] * 2, s=11, color=BLACK, zorder=6)
    ax.set_xlim(0, 20)
    ax.set_ylim(10, 0)
    ax.set_xticks(np.arange(20) + 0.5, range(20))
    ax.xaxis.tick_top()
    ax.xaxis.set_label_position("top")
    ax.set_yticks(np.arange(10) + 0.5, [20 * r for r in range(10)])
    ax.set_xlabel("w mod 20")
    ax.set_ylabel("first weight in row, 20 floor(w / 20)")
    ax.tick_params(length=0)
    ax.spines[:].set_visible(False)

    lg = blank(fig, [0.075, 1 - 6.75 / H, 0.895, 1.10 / H], (0, 20), (4, 0))
    for i, (k, name, fill, hatch) in enumerate(FAMILIES):
        x, y = (0, i) if i < 4 else (7.6, i - 4)
        swatch(lg, x, y + 0.2, 0.55, 0.6, fill, hatch)
        lg.text(x + 0.75, y + 0.5, f"{name} [{FAMILY_COUNT[k]}]", va="center", fontsize=8)
    x = 14.3
    lg.add_patch(Rectangle((x, 0.2), 0.55, 0.6, fill=False, edgecolor=BLACK, linewidth=2.2))
    star(lg, x + 0.28, 1.5)
    diamond(lg, x + 0.28, 2.5)
    lg.scatter([x + 0.20, x + 0.38], [3.5] * 2, s=11, color=BLACK)
    for i, t in enumerate((
        "Final Perreault Table 3 gap [6]",
        "Novelty candidate [4]",
        "Classical Table 3 closure [2]",
        "Two inequivalent witnesses [2]",
    )):
        lg.text(x + 0.75, i + 0.5, t, va="center", fontsize=8)

    fig.text(0.035, 1 - 7.00 / H, "b   Provenance: eight disjoint classes, 181 weights", fontsize=10, fontweight="bold", va="top")
    bar = blank(fig, [0.035, 1 - 7.68 / H, 0.935, 0.34 / H], (0, 181), (0, 1))
    tab = blank(fig, [0.035, 1 - 9.85 / H, 0.935, 2.10 / H], (0, 181), (9.9, 0))
    left, y = 0, 0.5
    for k, name, fill, hatch, n in CLASSES:
        bar.add_patch(Rectangle(
            (left, 0), n, 1, facecolor=fill, hatch=hatch,
            edgecolor="white" if not hatch else "#555555", linewidth=0 if not hatch else 0.4,
        ))
        bar.plot([left, left], [0, 1], color="white", lw=1.6)
        if n >= 6:
            bar.text(
                left + n / 2, 0.5, str(n), ha="center", va="center", fontsize=9, fontweight="bold",
                color=text_on(fill),
                bbox=dict(boxstyle="round,pad=0.1", facecolor="white", edgecolor="none") if hatch else None,
            )
        else:
            bar.text(left + n / 2, 1.12, str(n), ha="center", va="bottom", fontsize=9, fontweight="bold")
        left += n
        swatch(tab, 0, y - 0.32, 4, 0.64, fill, hatch)
        tab.text(9.5, y, str(n), ha="right", va="center", fontsize=8.5, fontweight="bold")
        tab.text(11.5, y, name, va="center", fontsize=8)
        ws = ranges(groups[k])
        if len(ws) > 98:
            cut = ws.rfind(", ", 0, 98)
            ws = ws[:cut + 1] + "\n" + ws[cut + 2:]
        tab.text(69, y - 0.32, ws, va="top", fontsize=7.8, linespacing=1.25)
        y += 1 + ws.count("\n") * 0.85
    tab.text(
        0, y + 0.15,
        "* Weights 165 and 171 in the prior archive were later traced to classical Wallis / Baumert-Hall ingredients. "
        "Worldwide priority is not claimed.",
        va="center", fontsize=7.5, color=MUTED,
    )
    assert left == 181
    save(fig, "closure_180")


def fig_frontier(frontier_rows):
    W, H = 10.5, 11.75
    fig = plt.figure(figsize=(W, H))
    head(
        fig,
        "Final 6 Frontier Weights & Dual Alternates: Zero Budgets & Exact PAF Cancellation",
        "Each block i enters s_i times. Its zeros use up the budget 180 - w, and weighted autocorrelations cancel at every nontrivial lag.",
    )
    vmax = max(int(abs(r["P"]).max()) for r in frontier_rows)
    cmap = LinearSegmentedColormap.from_list("okabe_div", [BLUE, "#8FC1DE", "#f4f4f4", "#EFB48C", VERM])
    norm = Normalize(-vmax, vmax)
    fig.text(0.035, 1 - 0.92 / H, "a   Weighted zeros per row, s_i z_i", fontsize=10, fontweight="bold", va="top")
    fig.text(0.455, 1 - 0.92 / H, "b   s_i PAF_i(h) at one lag from each pair {h, -h}", fontsize=10, fontweight="bold", va="top")
    LX, LW, RX, RW = 0.165, 0.225, 0.455, 0.43
    y = 1.85
    for n, r in enumerate(frontier_rows):
        if n in (0, 6):
            y += 0.40 * (n == 6)
            fig.text(
                0.035, 1 - (y - 0.30) / H,
                "Primary witnesses" if n == 0 else "Alternate witnesses, inequivalent to the primary at the same weight",
                fontsize=8.5, fontweight="bold", color=MUTED, va="center",
            )
            fig.add_artist(plt.Line2D([0.035, 0.97], [1 - (y - 0.17) / H] * 2, color=RULE, lw=0.8))
        fig.text(0.035, 1 - (y + 0.20) / H, f"w = {r['w']}", fontsize=11.5, fontweight="bold", va="center")
        fig.text(0.035, 1 - (y + 0.45) / H, r["tlabel"], fontsize=7.6, color=MUTED, va="center")
        fig.text(0.035, 1 - (y + 0.62) / H, r["glabel"], fontsize=7.5, color=MUTED, va="center")

        a = blank(fig, [LX, 1 - (y + 0.80) / H, LW, 0.80 / H], (0, 15.2), (0, 0.80))
        left = 0
        for idx in range(4):
            v = r["s"][idx] * r["z"][idx]
            col, hat = BLOCKS[idx]
            if v:
                a.add_patch(Rectangle((left, 0.42), v, 0.26, facecolor=col, hatch=hat, edgecolor="white", linewidth=1.2))
                a.text(
                    left + v / 2, 0.55, str(v), ha="center", va="center", fontsize=8, fontweight="bold",
                    bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none"),
                )
            left += v
        assert left == 180 - r["w"]
        a.plot([0, 0], [0.36, 0.74], color="#777777", lw=0.8)
        a.text(left + 0.3, 0.55, f"= {left}", va="center", fontsize=9, fontweight="bold")
        a.text(
            0, 0.20,
            f"s = ({', '.join(map(str, r['s']))})    z = ({', '.join(map(str, r['z']))})",
            va="center", fontsize=7.5, color=MUTED,
        )

        P = np.vstack([r["P"], r["P"].sum(axis=0, keepdims=True)])
        K = P.shape[1]
        g = blank(fig, [RX, 1 - (y + 0.83) / H, RW, 0.83 / H], (0, 22), (0.83, 0))
        for i in range(5):
            y0 = i * 0.155 + (0.05 if i == 4 else 0)
            for j in range(K):
                g.add_patch(Rectangle((j, y0), 1, 0.155, facecolor=cmap(norm(P[i, j])), edgecolor="white", linewidth=0.5))
                g.text(
                    j + 0.5, y0 + 0.08, str(int(P[i, j])), ha="center", va="center", fontsize=5.6,
                    color="white" if abs(P[i, j]) > 0.72 * vmax else INK,
                    fontweight="bold" if i == 4 else "normal",
                )
            g.text(-0.25, y0 + 0.08, "sum" if i == 4 else str(i + 1), ha="right", va="center", fontsize=6.5,
                   fontweight="bold" if i == 4 else "normal")
        if K < 22:
            g.text(K + 0.5, 0.33, f"{K} lag pairs", va="center", fontsize=7.5, color=MUTED)
        peak = int(abs(P[4]).max())
        assert peak == 0
        fig.text(0.894, 1 - (y + 0.30) / H, "max |sum over i|", fontsize=7.2, color=MUTED, va="center")
        fig.text(0.894, 1 - (y + 0.50) / H, f"= {peak}", fontsize=10, fontweight="bold", va="center")
        y += 1.06

    lg = blank(fig, [0.035, 1 - (y + 0.45) / H, 0.40, 0.40 / H], (0, 10), (1, 0))
    for i, (col, hat) in enumerate(BLOCKS):
        lg.add_patch(Rectangle((i * 2.2, 0.3), 0.7, 0.42, facecolor=col, hatch=hat, edgecolor="white", linewidth=0.8))
        lg.text(i * 2.2 + 0.85, 0.52, f"Block {i + 1}", va="center", fontsize=8)
    cax = fig.add_axes([RX, 1 - (y + 0.22) / H, 0.25, 0.12 / H])
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, cmap), cax=cax, orientation="horizontal", ticks=[-vmax, 0, vmax])
    cb.outline.set_visible(False)
    cax.tick_params(length=2, labelsize=7.5)
    fig.text(RX + 0.27, 1 - (y + 0.16) / H, "s_i PAF_i(h), shared scale", fontsize=8, va="center")
    fig.text(
        0.035, 1 - (y + 0.68) / H,
        "Lag pairs: 22 on groups of order 45, 7 on C15, 4 on C9. Columns follow lexicographic lag order within each group.\n"
        "Every record satisfies exact cancellation (max |sum_i s_i PAF_i(h)| = 0) and exact zero budget (sum_i s_i z_i = 180 - w).",
        fontsize=7.2, color=MUTED, va="center", linespacing=1.4,
    )
    save(fig, "frontier_diagnostics")


def fig_ineq_and_verification(ineq):
    W, H = 13.0, 9.2
    fig = plt.figure(figsize=(W, H))
    head(
        fig,
        "Dual-Witness Inequivalence (w = 167, 168) & Formal Verification Architecture",
        "Signed row and column permutations preserve common-zero counts of row pairs. Distinct histograms prove inequivalence.",
        0.03,
    )

    pair_labels = {
        167: [("primary", "GS C3^2xC5", BLUE, ""), ("alternate", "GS C45", ORANGE, "////")],
        168: [("primary", "GS C3^2xC5", BLUE, ""), ("alternate", "OD12 x C15", ORANGE, "////")],
    }

    for p, w in enumerate(DUAL):
        fig.text(0.03, 1 - (0.95 + p * 4.05) / H, f"{'ab'[p]}   w = {w}: common zeros in all 16,110 row pairs",
                 fontsize=10, fontweight="bold", va="top")
        ax = fig.add_axes([0.075, 1 - (3.90 + p * 4.05) / H, 0.43, 2.10 / H])
        for j, (role, label, col, hat) in enumerate(pair_labels[w]):
            hist = ineq[role, w]["hist"]
            for i, k in enumerate(range(0, 13, 2)):
                n = hist.get(k, 0)
                x = i + (j - 0.5) * 0.42
                if n:
                    ax.bar(x, n - 1, 0.39, bottom=1, color=col, hatch=hat, edgecolor="white", linewidth=0.6)
                ax.text(x, max(n, 1) * 1.18, f"{n:,}", ha="center", va="bottom", fontsize=6.4, color=INK if n else MUTED)
        ax.set_yscale("log")
        ax.set_ylim(1, 60000)
        ax.set_xlim(-0.6, 6.6)
        ax.set_yticks([1, 10, 100, 1000, 10000], ["1", "10", "100", "1,000", "10,000"])
        ax.minorticks_off()
        ax.set_xticks(range(7), range(0, 13, 2))
        ax.tick_params(length=2)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#e6e6e6", lw=0.6)
        ax.spines[["top", "right"]].set_visible(False)
        ax.set_xlabel("common zero positions in a row pair")
        ax.set_ylabel("row pairs (log scale)")

        lab = blank(fig, [0.075, 1 - (1.72 + p * 4.05) / H, 0.44, 0.50 / H], (0, 10), (2, 0))
        for j, (role, label, col, hat) in enumerate(pair_labels[w]):
            v = ineq[role, w]
            comps = v["comps"]
            c = (
                f"{len(comps)} zero-graph component{'s' * (len(comps) > 1)} of {comps[0]} rows"
                if len(set(comps)) == 1
                else "zero-graph components " + str(comps)
            )
            extra = c if w == 167 else f"GF(2) rank {v['rank2']}"
            swatch(lab, 0, j + 0.2, 0.35, 0.6, col, hat, "white")
            k = v["profiles"]
            lab.text(0.48, j + 0.5, label, va="center", fontsize=8.2, fontweight="bold")
            lab.text(2.45, j + 0.5, f"{k} distinct row profile{'s' * (k > 1)}, {extra}", va="center", fontsize=8.2)

    fig.text(
        0.03, 0.035,
        "Column histograms equal row histograms in all four matrices, so both pairs remain\n"
        "inequivalent even when transposition is allowed. Zero counts are printed with no bar.",
        fontsize=8, color=MUTED, va="center", linespacing=1.4,
    )

    fig.text(0.55, 1 - 0.95 / H, "c   End-to-end formal verification architecture", fontsize=10, fontweight="bold", va="top")
    ax = blank(fig, [0.55, 0.035, 0.43, 1 - 1.25 / H - 0.035], (0, 100), (100, 0))

    def box(x, y, w, h, title, lines, col, size=8.1):
        ax.add_patch(FancyBboxPatch(
            (x + 0.8, y + 0.8), w - 1.6, h - 1.6,
            boxstyle="round,pad=0.6,rounding_size=1.2",
            facecolor="white", edgecolor=col, linewidth=1.5,
        ))
        ax.text(x + 2.4, y + 3.0, title, fontsize=8.7, fontweight="bold", va="center")
        ax.text(x + 2.4, y + 5.5, "\n".join(lines), fontsize=size, va="top", linespacing=1.38)

    def arrow(x0, y0, x1, y1):
        ax.add_patch(FancyArrowPatch(
            (x0, y0), (x1, y1), arrowstyle="-|>", mutation_scale=9, color="#555555", lw=1.1, shrinkA=0, shrinkB=0,
        ))

    box(0, 0, 100, 13.5, "1. Canonical Certificate Archive (certificates_180.json)", [
        "181 primary + 2 alternate records, SHA-256 pinned",
        "176 Goethals-Seidel + 3 OD plug-ins + 4 fixed Paley/zero constructions",
        "Explicit 180 x 180 matrices in matrices/primary/ and matrices/alternates/",
    ], "#555555")

    box(0, 18.0, 48.5, 18.5, "2a. Codegen & Inverse Decoder", [
        "scripts/generate.py --check",
        "  8 Lean modules verified byte-for-byte",
        "scripts/decode_check.py",
        "  Inverse bitmask & OD decode",
        "  183 SHA-256 + both Gram checks",
    ], BLUE, size=7.8)

    box(51.5, 18.0, 48.5, 18.5, "2b. Standalone C++20 Corpus Audit", [
        "verification/verify_corpus.cpp",
        "  Zero warnings (-Wall -Wextra)",
        "  183 / 183 matrices PASS",
        "  11,858,400 exact int64 dot products",
        "  5 / 5 negative controls caught",
    ], ORANGE, size=7.8)

    arrow(24, 13.8, 24, 17.7)
    arrow(76, 13.8, 76, 17.7)
    arrow(24, 36.8, 24, 41.2)
    arrow(76, 36.8, 76, 41.2)

    box(0, 41.5, 100, 40.5, "3. Formal Lean 4.36.0 + Mathlib Proof (15 modules)", [
        "WeighingMatrix.weighing_matrix_conjecture_m45: all w <= 4 * 45",
        "WeighingMatrix.weighing_matrix_180_int: all 0 <= w <= 180",
        "Alternates: WeighingMatrix.w167_cyclic, WeighingMatrix.w168_od12",
    ], GREEN)

    ax.text(2.4, 56.4, "Four parallel certificate lanes (8 generated + 7 handwritten modules)", fontsize=7.8, color=MUTED, va="center")
    lanes = ["Weights0 (43 GS)", "D175 > Weights1 (40)", "D177 > Weights2 (42)", "Weights3 (50) + Range"]
    for i, label in enumerate(lanes):
        x = 2.4 + i * 24.0
        ax.add_patch(Rectangle((x, 58.3), 22.8, 5.0, facecolor="#E3F3EE", edgecolor=GREEN, linewidth=0.7))
        ax.text(x + 11.4, 60.8, label, ha="center", va="center", fontsize=6.4)

    ax.text(2.4, 65.4, "\n".join([
        "Strict build: lake --wfail build (0 warnings, 0 sorry, 0 forbidden tokens)",
        "Axioms: [propext, Classical.choice, Quot.sound] only",
        "Exact rfl definitional match to FormalConjectures IsWeighingMatrix",
        "181 primary + 2 alternate formal existence theorems",
    ]), fontsize=8.0, va="top", linespacing=1.42)

    arrow(50, 82.3, 50, 86.2)

    box(0, 86.5, 100, 13.5, "4. Independent Kernel Replay & Challenge Audit", [
        "lake env leanchecker -v: 15 / 15 compiled modules verified individually",
        "audit_template/Challenge.lean + scripts/comparator.py (Linux CI)",
        "SHA256SUMS covers every tracked file in the repository",
    ], "#444444")

    save(fig, "inequivalence_and_verification")


def main():
    cells, groups, frontier_rows, ineq = compute_all_data()
    fig_closure(cells, groups)
    fig_frontier(frontier_rows)
    fig_ineq_and_verification(ineq)
    print("All 3 figures generated and verified.")


if __name__ == "__main__":
    main()
