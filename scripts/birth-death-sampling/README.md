# Birth-death-sampling: numerical checks against the forward process

The density in `PhyloLean/BirthDeath/Sampling.lean` is proved to be built from Stadler's closed forms, which are proved to solve the model's equations. That it is the law of the forward process is proved in `PhyloLean/BirthDeath/Forward`; these scripts also check it by simulation. They are plain Python 3, with no dependencies.

| Script | Checks | Simulation | Formula |
|---|---|---|---|
| `joint.py` | P(one sample) | 0.3427 ± 0.0008 | 0.3434 |
| | P(two samples) | 0.1315 ± 0.0005 | 0.1308 |
| | E[node height \| two samples] | 0.8575 ± 0.0019 | 0.8561 |
| `joint_subcritical.py` | P(one sample) | 0.3675 ± 0.0008 | 0.3673 |
| | P(two samples) | 0.0584 ± 0.0004 | 0.0588 |
| | E[node height \| two samples] | 1.5733 ± 0.0024 | 1.5758 |
| `conditional.py` (30M runs) | P(the two present tips form a cherry) | 0.6561 ± 0.0016 | 0.6578 |
| | E[lower node] | 0.4779 ± 0.0010 | 0.4773 |
| | E[root] | 0.9560 ± 0.0009 | 0.9561 |
| | n = 2: E[node] | 0.8769 ± 0.0007 | 0.8769 |

All agree within about one standard error.
