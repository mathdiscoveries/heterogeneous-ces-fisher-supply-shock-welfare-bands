"""Draw the figure of the paper from the functions in compute.py."""
import pathlib
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compute  # noqa: E402

NAVY, BLUE, PALE = '#12355b', '#2f6db5', '#a9c6e8'
ORANGE, GREY, INK = '#c4511c', '#8a94a3', '#1f2937'


def draw_chain(ax):
    """Dominant spending links for sigma = (3/4, 1/4, 1/2), focal buyer 1."""
    ax.set_xlim(-0.45, 3.05)
    ax.set_ylim(-0.6, 1.65)
    ax.set_aspect('equal')
    ax.axis('off')
    names = ['buyer 1', 'buyer 2\n$r=3$', 'buyer 3\n$r=1$']
    jumps = ['+4', '−6', '+3']
    for c in range(3):
        ax.add_patch(Circle((c, 1.0), 0.2, fc='white', ec=NAVY, lw=1.4))
        ax.text(c, 1.0, 'abc'[c], ha='center', va='center', fontsize=10,
                color=INK, style='italic')
        ax.text(c, 1.4, jumps[c], ha='center', va='center', fontsize=11,
                color=BLUE if jumps[c][0] == '+' else ORANGE,
                fontweight='bold')
        ax.add_patch(FancyBboxPatch((c - 0.33, -0.42), 0.66, 0.5,
                                    boxstyle='round,pad=0.02', fc='#eef3f9',
                                    ec=GREY, lw=0.8))
        ax.text(c, -0.17, names[c], ha='center', va='center', fontsize=8,
                color=INK)
        ax.add_patch(FancyArrowPatch((c, 0.12), (c, 0.78), arrowstyle='-',
                                     color=NAVY, lw=2.4))
        if c:
            ax.add_patch(FancyArrowPatch((c - 0.16, 0.12), (c - 0.88, 0.84),
                                         arrowstyle='-', color=NAVY, lw=1.0))
    ax.text(2.35, 1.4, 'effect on\nbuyer 1', ha='left', va='center',
            fontsize=8, color=INK)
    ax.text(2.35, 1.0, 'goods', ha='left', va='center', fontsize=8,
            color=INK)
    ax.set_title('Extremal chain of buyers and goods', fontsize=9.5,
                 color=INK)


def draw_sums(ax):
    """Largest q-sums of the elasticities of buyer 1 below their bound."""
    rows = compute.figure_rows()
    for count, row in enumerate(rows):
        ax.plot(range(4), [0, row[0], row[0] + row[1], sum(row)], color=PALE,
                lw=0.8, label=f'{len(rows)} random markets' if not count
                else None)
    for eps, style in ((0.1, ':'), (0.01, '--')):
        row = sorted(compute.elasticities(
            compute.chain(3, 3, eps), [0.75, 0.25, 0.5])[0], reverse=True)
        ax.plot(range(4), [0, row[0], row[0] + row[1], sum(row)],
                color=ORANGE, ls=style, lw=1.4,
                label=rf'chain, $\varepsilon={eps}$')
    ax.plot(range(4), [0, 4, 7, 1], color=NAVY, marker='o', ms=4, lw=1.8,
            label='bound $(4,3,-6)$')
    ax.set_xticks(range(4))
    ax.set_xlabel('number $q$ of goods', fontsize=9)
    ax.set_title('Largest sum of $q$ elasticities, buyer 1', fontsize=9.5,
                 color=INK)
    ax.set_ylim(-0.2, 11.4)
    ax.set_yticks(range(0, 8))
    ax.legend(loc='upper left', fontsize=8, frameon=False)


def draw_growth(ax):
    """Exponent L for n buyers with a common elasticity, n = m."""
    ns = list(range(2, 21))
    for sigma, color, style in ((0.45, ORANGE, '-'), (0.5, NAVY, '--'),
                                (0.6, BLUE, '-')):
        r = (1 - sigma) / sigma
        ys = [sum(r ** t for t in range(1, n)) for n in ns]
        ax.plot(ns, ys, color=color, ls=style, lw=1.8)
        ax.text(20.4, ys[-1], rf'$\sigma={sigma}$', color=color, fontsize=8.5,
                va='center')
    ax.set_xlim(2, 24.8)
    ax.set_yscale('log')
    ax.set_xticks([2, 5, 10, 15, 20])
    ax.set_xlabel('number of buyers and goods', fontsize=9)
    ax.set_title('Exponent $L$ for equal elasticities', fontsize=9.5,
                 color=INK)


def main():
    plt.rcParams.update({'font.family': 'serif', 'font.size': 8.5,
                         'mathtext.fontset': 'cm', 'axes.edgecolor': GREY,
                         'axes.spines.top': False,
                         'axes.spines.right': False})
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 2.85), dpi=300,
                             gridspec_kw={'width_ratios': [1.15, 1, 1]})
    for ax, draw in zip(axes, (draw_chain, draw_sums, draw_growth)):
        draw(ax)
    fig.tight_layout(pad=0.4, w_pad=1.6)
    fig.savefig(HERE / 'hero_graphic.png', dpi=300)


if __name__ == '__main__':
    main()
