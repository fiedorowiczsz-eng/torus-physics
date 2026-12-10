"""Dimensionless exponential-metric curvature along an ingoing null ray at E=1."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

y = np.geomspace(0.06,5,500)
kretschmann = 4*(7-16*y+12*y*y)*np.exp(-4/y)/y**8
tidal = y**-4
fig, axes = plt.subplots(1,2,figsize=(8,3.8),layout="constrained")
series = ((kretschmann, "Skalar Kretschmanna", r"$M^4 K$", "#007483"),
          (tidal, "Krzywizna wzdłuż promienia", r"$M^2 |R_{e k e k}|$", "#9b4635"))
for ax,(values,title,label,color) in zip(axes,series):
    ax.loglog(y,values,color=color,linewidth=2.7)
    ax.set_xlabel(r"Promień izotropowy  $r/M$")
    ax.set_ylabel(label)
    ax.set_title(title,fontsize=12,loc="left")
    ax.grid(which="major",color="#dddddd",linewidth=.7)
    ax.spines[['top','right']].set_visible(False)
    ax.set_xticks([.1,.3,1,3], labels=["0,1","0,3","1","3"])
    ax.tick_params(labelsize=9)
fig.savefig(Path(__file__).with_name("krzywizna.png"),dpi=170)
