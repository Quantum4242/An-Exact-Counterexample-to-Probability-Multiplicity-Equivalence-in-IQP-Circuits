#!/usr/bin/env python3
"""Independent exact-integer audit for IQP-cycle-space-certificate.lean.

This script verifies the graph-specific combinatorial data used by the Lean
candidate. It is a supporting audit, not a substitute for Lean kernel checking.
"""
from collections import Counter

G = [(0,4),(5,6),(4,7),(1,8),(2,8),(7,8),(3,9),(5,9),(6,9),(7,9),(8,9)]
H = [(0,4),(1,7),(5,7),(2,8),(3,8),(6,8),(4,9),(5,9),(6,9),(7,9),(8,9)]
TREE_G = [0,1,2,3,4,5,6,7,9]
TREE_H = [0,1,2,3,4,5,6,7,8]
SUBTREE_G = [1,64,17,2,4,262,8,96,407]
SUBTREE_H = [1,2,130,4,8,268,17,162,332]
CYCLES_G = [386,1568]
CYCLES_H = [644,1312]

# Imported output permutation from the original certificate.
MATE = [0, 1, 2, 3, 4, 5, 12, 7, 8, 9, 33, 11, 65, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 29, 24, 25, 26, 60, 28, 92, 30, 31, 32, 6, 40, 35, 36, 37, 38, 39, 34, 41, 42, 43, 44, 519, 46, 47, 132, 49, 50, 57, 52, 53, 54, 55, 56, 51, 58, 59, 23, 61, 62, 63, 64, 10, 66, 67, 136, 69, 70, 71, 72, 73, 74, 75, 76, 523, 150, 79, 258, 81, 82, 83, 84, 102, 86, 87, 88, 89, 90, 91, 27, 93, 94, 423, 160, 97, 98, 99, 100, 101, 85, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 177, 114, 115, 116, 117, 118, 189, 120, 121, 122, 123, 124, 125, 126, 127, 128, 513, 48, 131, 68, 133, 134, 525, 80, 137, 138, 139, 140, 141, 163, 143, 130, 145, 146, 172, 148, 178, 142, 151, 152, 198, 154, 155, 156, 157, 158, 455, 96, 161, 162, 78, 164, 165, 166, 167, 168, 195, 170, 171, 149, 173, 174, 175, 176, 113, 153, 179, 180, 181, 182, 183, 202, 185, 186, 187, 188, 119, 190, 191, 192, 193, 194, 169, 196, 197, 184, 199, 200, 293, 216, 203, 204, 205, 206, 207, 208, 209, 225, 211, 212, 213, 214, 246, 210, 217, 218, 317, 220, 221, 222, 223, 224, 294, 226, 227, 228, 229, 230, 543, 232, 233, 234, 235, 236, 237, 238, 239, 337, 241, 242, 243, 244, 245, 215, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 264, 259, 260, 261, 262, 263, 144, 265, 266, 267, 268, 269, 297, 271, 272, 273, 274, 147, 276, 277, 278, 279, 280, 308, 282, 283, 284, 285, 286, 574, 288, 289, 290, 291, 292, 201, 275, 295, 296, 270, 298, 299, 312, 301, 302, 303, 304, 305, 306, 307, 300, 309, 310, 347, 330, 313, 314, 315, 316, 219, 318, 319, 384, 321, 322, 323, 324, 534, 326, 327, 328, 538, 340, 331, 332, 333, 334, 335, 336, 240, 338, 339, 396, 341, 342, 343, 550, 345, 346, 311, 348, 349, 350, 351, 352, 353, 420, 355, 424, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 437, 372, 441, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 320, 385, 386, 540, 388, 643, 344, 391, 392, 393, 402, 395, 404, 397, 398, 399, 400, 450, 281, 403, 390, 405, 406, 438, 408, 409, 410, 462, 412, 470, 414, 415, 416, 417, 418, 419, 354, 421, 422, 95, 356, 425, 426, 427, 428, 685, 430, 431, 432, 433, 434, 435, 436, 371, 413, 439, 440, 373, 442, 443, 573, 445, 446, 447, 448, 449, 401, 451, 452, 453, 454, 231, 456, 457, 458, 459, 460, 715, 444, 463, 464, 465, 466, 498, 468, 469, 476, 471, 472, 473, 474, 475, 605, 477, 478, 639, 480, 481, 482, 686, 484, 700, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 467, 499, 691, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 129, 514, 515, 516, 517, 518, 45, 528, 521, 522, 77, 524, 135, 773, 527, 520, 529, 530, 531, 532, 533, 325, 535, 536, 394, 329, 539, 387, 541, 542, 159, 544, 545, 546, 645, 548, 549, 537, 551, 552, 553, 554, 555, 582, 557, 558, 783, 560, 561, 660, 563, 564, 565, 566, 718, 568, 569, 570, 571, 572, 483, 287, 575, 576, 577, 578, 579, 580, 649, 556, 583, 584, 771, 586, 587, 664, 589, 590, 591, 592, 593, 594, 595, 705, 597, 598, 730, 786, 601, 602, 603, 604, 485, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 674, 617, 618, 619, 620, 621, 795, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 723, 634, 635, 636, 637, 638, 479, 640, 641, 642, 389, 644, 526, 646, 647, 648, 777, 650, 651, 652, 653, 654, 655, 656, 657, 562, 659, 588, 661, 662, 663, 658, 665, 666, 667, 668, 669, 670, 671, 672, 673, 616, 675, 676, 677, 678, 807, 680, 681, 682, 683, 684, 429, 567, 687, 688, 689, 690, 500, 692, 693, 797, 695, 696, 697, 698, 699, 599, 701, 702, 766, 704, 596, 720, 707, 708, 709, 710, 711, 712, 713, 714, 461, 716, 717, 622, 719, 706, 721, 722, 633, 724, 725, 726, 727, 728, 729, 694, 731, 732, 733, 734, 1003, 736, 737, 738, 739, 740, 741, 742, 743, 744, 822, 746, 747, 748, 749, 750, 975, 752, 753, 754, 755, 756, 757, 758, 759, 825, 761, 762, 763, 764, 765, 703, 767, 768, 769, 770, 547, 772, 581, 774, 775, 776, 585, 788, 779, 792, 781, 782, 559, 784, 785, 600, 787, 778, 789, 790, 791, 780, 793, 794, 407, 796, 411, 811, 799, 800, 801, 808, 803, 804, 805, 806, 679, 802, 809, 810, 798, 812, 813, 814, 815, 816, 817, 818, 857, 820, 821, 745, 823, 824, 760, 924, 827, 828, 829, 830, 831, 832, 897, 840, 835, 836, 837, 838, 839, 834, 841, 842, 843, 844, 909, 846, 847, 912, 849, 850, 934, 852, 853, 854, 855, 856, 819, 858, 859, 931, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 938, 875, 952, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 951, 892, 955, 894, 895, 896, 833, 898, 899, 900, 901, 902, 845, 904, 905, 906, 907, 908, 903, 910, 911, 848, 913, 914, 915, 916, 917, 826, 919, 920, 921, 922, 923, 918, 925, 926, 927, 928, 929, 930, 860, 932, 933, 851, 935, 936, 965, 874, 939, 940, 941, 942, 943, 944, 945, 966, 947, 948, 949, 950, 891, 876, 953, 954, 893, 956, 957, 958, 959, 960, 961, 962, 963, 964, 937, 946, 967, 968, 969, 980, 971, 972, 973, 974, 751, 976, 977, 978, 979, 970, 981, 982, 1018, 984, 985, 986, 1020, 988, 989, 1005, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 735, 1004, 990, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 983, 1019, 987, 1021, 1022, 1023]

def bit(n, i):
    return (n >> i) & 1

def hamming(x):
    return x.bit_count()

def edge_weight(s):
    return s.bit_count()

def edge_boundary(edges, subset):
    out = 0
    for j, (u, v) in enumerate(edges):
        if bit(subset, j):
            out ^= (1 << u) | (1 << v)
    return out

def tree_rep(tree, subtrees, x):
    out = 0
    for edge_index, vertex_side in zip(tree, subtrees):
        parity = (x & vertex_side).bit_count() % 2
        if parity:
            out |= 1 << edge_index
    return out

def cycle_toggles(base, c1, c2):
    return [base, base ^ c1, base ^ c2, base ^ c1 ^ c2]

def cycle_row(base, c1, c2):
    sizes = [edge_weight(s) for s in cycle_toggles(base, c1, c2)]
    return tuple(sizes.count(k) for k in range(12))

def predicted_row(edges, tree, subtrees, cycles, x):
    if hamming(x) % 2:
        return (0,) * 12
    return cycle_row(tree_rep(tree, subtrees, x), *cycles)

def check_graph(name, edges, tree, subtrees, cycles):
    assert len(edges) == 11 and len(tree) == 9
    cmasks = [0, cycles[0], cycles[1], cycles[0] ^ cycles[1]]

    # The tree representative has boundary x for every even x.
    assert all(edge_boundary(edges, tree_rep(tree, subtrees, x)) == x
               for x in range(1024) if hamming(x) % 2 == 0)

    # The four cycle toggles are exactly the kernel of the boundary map.
    kernel = [s for s in range(2048) if edge_boundary(edges, s) == 0]
    assert kernel == cmasks

    # Every edge subset belongs to the four-element fiber over its boundary.
    for s in range(2048):
        x = edge_boundary(edges, s)
        rep = tree_rep(tree, subtrees, x)
        assert s in cycle_toggles(rep, *cycles)

    # Conversely, the four toggles all lie in the corresponding fiber.
    for x in range(1024):
        if hamming(x) % 2 == 0:
            rep = tree_rep(tree, subtrees, x)
            assert all(edge_boundary(edges, s) == x
                       for s in cycle_toggles(rep, *cycles))

    print(f"{name}: kernel={kernel}; 512 even outputs each have exactly 4 representatives")

check_graph("G", G, TREE_G, SUBTREE_G, CYCLES_G)
check_graph("H", H, TREE_H, SUBTREE_H, CYCLES_H)

assert len(MATE) == 1024 and sorted(MATE) == list(range(1024))
assert all(hamming(x) == hamming(MATE[x]) for x in range(1024))
assert all(predicted_row(G, TREE_G, SUBTREE_G, CYCLES_G, x) ==
           predicted_row(H, TREE_H, SUBTREE_H, CYCLES_H, MATE[x])
           for x in range(1024))

hist_g = Counter((hamming(x), predicted_row(G, TREE_G, SUBTREE_G, CYCLES_G, x))
                 for x in range(1024))
hist_h = Counter((hamming(x), predicted_row(H, TREE_H, SUBTREE_H, CYCLES_H, x))
                 for x in range(1024))
assert hist_g == hist_h

print("mate: permutation of 0..1023; Hamming weight preserved")
print("compressed cycle rows: all 1024 output labels match")
print(f"distinct (Hamming weight, coefficient row) classes: {len(hist_g)}")
print("All exact-integer checks passed.")

# Independent dynamic-programming check of the exact integer coefficient
# recurrence used by the Lean bridge.  This is an audit only; Lean's
# `decide_cbv` theorem is the proof certificate.
def recurrence_table(edges):
    table = {(0, 0): 1}
    for u, v in edges:
        shift = (1 << u) | (1 << v)
        nxt = {}
        for (x, k), count in table.items():
            nxt[(x, k)] = nxt.get((x, k), 0) + count
            nxt[(x ^ shift, k + 1)] = nxt.get((x ^ shift, k + 1), 0) + count
        table = nxt
    return table

rec_g = recurrence_table(G)
rec_h = recurrence_table(H)
for x in range(1024):
    row_g = tuple(rec_g.get((x, k), 0) for k in range(12))
    row_h = tuple(rec_h.get((x, k), 0) for k in range(12))
    assert row_g == predicted_row(G, TREE_G, SUBTREE_G, CYCLES_G, x)
    assert row_h == predicted_row(H, TREE_H, SUBTREE_H, CYCLES_H, x)
    assert row_g == tuple(rec_h.get((MATE[x], k), 0) for k in range(12))

print("integer recurrence rows: G/H agree with cycle-space rows for all 1024 outputs")
print("integer recurrence rows: G and H match under mate for all 1024 outputs")
