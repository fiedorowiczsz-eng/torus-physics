"""Tabela 2 EHT Sgr A* VI, kolumna GRMHD, arXiv:2311.09484."""
from pathlib import Path
import math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

# Mediana, dolne i górne odchylenie w punktach procentowych.
methods = ['eht-imaging', 'SMILI', 'DIFMAP', 'mG-ring']
priors = {
    'Keck': ([(-4, 10, 9), (-6, 10, 13), (-8, 9, 9), (-13, 11, 11)], '#006569', .13, 'o'),
    'VLTI': ([(-8, 9, 9), (-10, 10, 12), (-12, 8, 10), (-17, 10, 11)], '#6b539d', -.13, 's'),
}
fig, ax = plt.subplots(figsize=(7.1, 3.9))
for name, (records, color, offset, marker) in priors.items():
    for row, (median, low, high) in enumerate(records):
        ax.errorbar(median, 3-row+offset, xerr=[[low],[high]], fmt=marker, markersize=5,
                    color=color, capsize=3, linewidth=1.8, label=name if row == 0 else None)
delta = 100*(2*math.e/(3*math.sqrt(3))-1)
ax.axvline(0, color='#56636a', linewidth=1.1, label='Schwarzschild')
ax.axvline(delta, color='#b74523', linestyle='--', linewidth=1.5, label='Metryka wykładnicza (+4,63%)')
ax.set_yticks(range(4), methods[::-1])
ax.set_xlim(-30, 11)
ax.set_ylim(-.6, 3.6)
ax.spines[['left','right','top']].set_visible(False)
ax.tick_params(axis='y', length=0)
ax.grid(axis='x', color='#bec7c9', alpha=.4)
ax.set_axisbelow(True)
ax.set_xlabel('Odchylenie rozmiaru cienia od wartości Schwarzschilda (%)')
handles, labels = ax.get_legend_handles_labels()
ordered=['Keck','VLTI','Schwarzschild','Metryka wykładnicza (+4,63%)']
ax.legend([handles[labels.index(x)] for x in ordered], ordered, ncols=2, frameon=False,
          loc='upper left', bbox_to_anchor=(-.02,-.26), fontsize=9)
fig.subplots_adjust(left=.18, right=.97, top=.97, bottom=.33)
fig.savefig(Path(__file__).with_name('cien-eht.png'), dpi=180, facecolor='white')
