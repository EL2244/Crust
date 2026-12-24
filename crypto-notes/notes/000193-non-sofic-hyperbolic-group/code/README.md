# The construction over small fields

`small_fields.py` computes the numbers in Sections 2.4 and 2.6 of [the paper](../non-sofic-hyperbolic-group.pdf). They illustrate the idea, and no proof depends on them.

It finds the exact dimension of the space *L<sub>v</sub>* of low-degree functions at a vertex, with and without the field automorphism that the paper writes as a bar. It also checks that over the field with four elements, where the code angles are too small for the theorem, the lamps really can be put out.

It needs only Python 3.8 or later, and takes a few seconds.

    $ python3 small_fields.py
    girth   q  bar  triangles  dim L_v  code angle
        6   4   no         64        8       45.00
        6  16   no       4096      512       45.00
        6  64   no     262144    32768       45.00
        6   4  yes         64       10       56.25
        6  16  yes       4096      784       68.91
        6  64  yes     262144    57472       78.93
        8   4  yes        256       28       39.38
        8  16  yes      65536    10514       57.76
    For q = 4, phi is a coboundary on X: True

`figures.py` draws `../figures/rings.svg` and writes the TikZ picture `../tex/fig-angles.tex`, which the paper inputs. It tiles the hyperbolic plane by reflecting a triangle with angles 45°, 60° and 60° in its sides, and tiles the sphere by three great circles. It needs the packages in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The stored svg is lettered in Inter 4.1 (TrueType); with another font only the lettering and its spacing change.

    $ python3 figures.py
