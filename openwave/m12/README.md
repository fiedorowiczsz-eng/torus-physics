# M12 periodic lattice solver

This is a self-contained implementation of the [canonical M12 split flow](https://github.com/openwave-labs/openwave/blob/69684b11f2d6f0d1f60acedab32cea3a60157c48/openwave/xperiments/m12_torphy/research/m12_theory_canonical.md#L27-L116) with two complex amplitudes and real, noncompact link fields. The linked commit identifies the equations. The numerical source has its own SHA-256 in SHA256SUMS. The [M12.2 protocol materials](../m12_2/README.md) include a separate reference, diagnostic reader and controls. The solver and this short development replay can be used on their own.

## Offline replay

Use CPython 3.12.16, NumPy 2.3.5, a little-endian CPU with binary64 rounding to nearest and a fresh output directory outside this folder. The only external dependency is `numpy==2.3.5`. Prepare it in an isolated environment before replay. The driver checks both versions before taking a step. With this folder as the working directory, verify the manifest against an independently supplied digest first.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B replay.py ../new-replay
```

The driver sets the numerical library thread limits to one before importing NumPy. It checks the source, labels and input digests. It writes one lossless NPZ for each development case and time step, keeping the initial state, every complete step and the fixed matter background. Use numpy.load with allow_pickle=False. The output arrays z, A and E have time first, then x,y,z and the component or direction last. The step index n starts at zero.

## Method and scope

For a call Model().step(z,A,E,h,omit_first_x=False), the in-memory array z is complex128 with shape (nx,ny,nz,2) and the two real float64 fields have shape (3,nx,ny,nz). The lattice spacing and ℏ are both 1. The couplings κ, λ and q are each 1/2. Each step performs P B X Y Z S Z Y X B P. Every stage lasts half the signed step except S, which uses the full step and density at entry. P updates A by −(h/2) E. B updates E by +(h/2) b(A), with b the backward curl of the plaquette field. Each axis uses a line gauge, Fourier propagation and continuity with the conserved circulating current. There is no projection or norm reset. Leave the historical omission switch off for the normal path.

D4 and D5 are deterministic development fixtures on 4×5×6 and 5×6×7 grids. Matter columns (u,v) give (u+iv)/128. Link potentials are integers divided by 64 and electric numerators are divided by 32768 times the number of sites. The initial density mean stays fixed. The gauge integer divided by 32 is supplied for independent covariance checks. The driver restarts each level from the original CSV and uses 6, 12 and 24 steps of 1/40, 1/80 and 1/160 to reach 0.15. It contains no primary fixtures or historical pilot outcomes.

Successful replay means the forward arrays were produced. Separate evidence is needed to check numerical agreement, controls and refinement. These development cases assign no physical score. Keep the version, input digests and raw record together when citing a result.
