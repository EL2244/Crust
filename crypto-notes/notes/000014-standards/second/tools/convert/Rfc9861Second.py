from Rfc9861 import noble, vdaf

FORMATS = {"second-noble-k12": lambda path: noble(path, "second."), "second-vdaf-xof": lambda path: vdaf(path, "second.")}
