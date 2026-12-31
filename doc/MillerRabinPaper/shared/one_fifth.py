from fractions import Fraction as F

alpha = F(559, 1250)
assert F(1, 5) - alpha**2 == F(19, 1562500)
cuts = (18, 60, 80, 99)
anchors = [(8, F(324969, 100000)), (16, F(85669, 20000)),
           (32, F(65379, 12500))]
assert len(anchors) == len(cuts) - 1
for a, u, (b, d) in zip(cuts, cuts[1:], anchors):
    left = alpha * a - b
    right = d - (F(1, 2) - alpha) * u
    assert left > 0 and right > 0
    print((a, u), left, right)
