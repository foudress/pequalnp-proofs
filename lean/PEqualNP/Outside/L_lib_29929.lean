import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29929

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [0, 6], [3, 11], [4, 10], [5, 13], [1, 14], [0, 7], [2, 8], [0, 2], [2, 3], [4, 12], [3, 10], [4, 5], [1, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [75, 1, 2, 0, 0, 76, 7, 28, 77, 75, 0, 69, 78, 74, 79]), (13, [80, 0, 81, 80, 82, 0, 83, 84, 85, 80, 82, 86, 82, 0, 87]), (8, [0, 88, 0, 3, 88, 88, 88, 88, 0, 6, 88, 89, 88, 88, 88]), (14, [0, 0, 90, 4, 91, 91, 92, 93, 94, 5, 91, 95, 91, 91, 0]), (11, [96, 97, 96, 0, 98, 99, 100, 101, 102, 103, 0, 0, 104, 105, 106]), (11, [107, 108, 107, 0, 109, 99, 110, 111, 112, 103, 0, 0, 104, 113, 106]), (9, [114, 115, 0, 0, 115, 115, 115, 115, 115, 0, 115, 116, 115, 115, 115]), (13, [80, 0, 117, 80, 118, 0, 8, 119, 120, 80, 118, 121, 118, 0, 87]), (1, [0, 0, 122, 9, 123, 123, 0, 124, 125, 11, 123, 126, 123, 123, 123]), (11, [127, 10, 127, 0, 128, 129, 130, 131, 132, 133, 0, 0, 134, 135, 136]), (14, [0, 0, 137, 97, 138, 138, 92, 139, 140, 108, 138, 141, 138, 138, 0]), (0, [0, 142, 0, 143, 144, 145, 146, 147, 148, 0, 12, 27, 149, 150, 151]), (4, [152, 13, 153, 152, 0, 0, 20, 154, 155, 152, 156, 157, 156, 0, 158]), (9, [114, 159, 0, 0, 159, 159, 14, 17, 160, 0, 159, 161, 159, 159, 159]), (14, [0, 0, 162, 163, 138, 138, 164, 165, 166, 15, 138, 141, 138, 138, 0]), (11, [167, 108, 167, 0, 168, 169, 170, 171, 172, 16, 0, 0, 173, 113, 174]), (8, [0, 175, 0, 103, 175, 176, 176, 176, 0, 176, 176, 177, 176, 178, 176]), (14, [0, 0, 137, 179, 138, 138, 164, 139, 140, 18, 138, 141, 138, 138, 0]), (8, [0, 180, 0, 19, 180, 180, 176, 180, 0, 180, 180, 181, 180, 180, 180]), (11, [107, 182, 107, 0, 183, 184, 185, 171, 172, 103, 0, 0, 186, 187, 188]), (9, [114, 159, 0, 0, 159, 159, 21, 24, 160, 0, 159, 161, 159, 159, 159]), (14, [0, 0, 162, 163, 138, 138, 92, 165, 166, 22, 138, 141, 138, 138, 0]), (11, [167, 108, 167, 0, 189, 169, 170, 171, 172, 23, 0, 0, 173, 113, 174]), (8, [0, 175, 0, 103, 175, 190, 190, 190, 0, 190, 190, 191, 190, 175, 190]), (14, [0, 0, 137, 179, 138, 138, 92, 139, 140, 25, 138, 141, 138, 138, 0]), (8, [0, 180, 0, 26, 180, 180, 190, 180, 0, 180, 180, 181, 180, 180, 180]), (11, [107, 182, 107, 0, 192, 184, 185, 171, 172, 103, 0, 0, 186, 187, 188]), (2, [193, 194, 0, 0, 195, 196, 197, 198, 199, 194, 194, 0, 200, 201, 202]), (13, [80, 0, 203, 80, 204, 0, 29, 41, 205, 80, 204, 206, 204, 0, 87]), (1, [0, 0, 207, 30, 208, 208, 0, 209, 210, 32, 208, 211, 208, 208, 208]), (11, [127, 31, 127, 0, 128, 129, 130, 131, 132, 133, 0, 0, 134, 135, 136]), (14, [0, 0, 90, 97, 212, 212, 92, 93, 94, 108, 212, 213, 212, 212, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 142, 0, 214, 215, 145, 216, 147, 148, 0, 33, 40, 149, 217, 151]), (9, [114, 218, 0, 0, 218, 218, 34, 37, 160, 0, 218, 219, 218, 218, 218]), (14, [0, 0, 165, 165, 212, 212, 92, 165, 165, 35, 212, 213, 212, 212, 0]), (11, [167, 108, 167, 0, 109, 169, 170, 171, 172, 36, 0, 0, 173, 113, 174]), (8, [0, 175, 0, 103, 175, 190, 190, 190, 0, 190, 190, 191, 190, 175, 190]), (14, [0, 0, 90, 179, 212, 212, 92, 93, 94, 38, 212, 213, 212, 212, 0]), (11, [167, 108, 167, 0, 109, 169, 170, 171, 172, 39, 0, 0, 173, 113, 174]), (8, [0, 220, 0, 103, 175, 221, 190, 221, 0, 221, 221, 222, 221, 175, 221]), (2, [193, 223, 0, 0, 195, 196, 197, 198, 199, 223, 223, 0, 200, 201, 202]), (14, [0, 0, 90, 42, 212, 212, 92, 93, 94, 55, 212, 213, 212, 212, 0]), (9, [114, 224, 0, 0, 225, 226, 165, 179, 160, 0, 43, 54, 227, 228, 229]), (5, [44, 0, 230, 49, 231, 0, 232, 233, 234, 235, 231, 236, 231, 231, 0]), (6, [0, 237, 238, 45, 237, 237, 0, 0, 46, 239, 237, 240, 237, 237, 237]), (11, [241, 97, 241, 0, 98, 242, 100, 243, 244, 245, 0, 0, 246, 105, 247]), (8, [0, 248, 0, 47, 248, 248, 248, 48, 0, 249, 248, 250, 248, 248, 248]), (11, [96, 251, 96, 0, 252, 253, 254, 255, 102, 103, 0, 0, 256, 257, 106]), (11, [96, 251, 96, 0, 252, 258, 254, 101, 102, 103, 0, 0, 259, 257, 260]), (6, [0, 237, 238, 50, 237, 237, 0, 0, 51, 239, 237, 240, 237, 237, 237]), (11, [241, 97, 241, 0, 98, 261, 100, 243, 244, 245, 0, 0, 262, 105, 247]), (8, [0, 248, 0, 52, 248, 248, 248, 53, 0, 249, 248, 250, 248, 248, 248]), (11, [96, 251, 96, 0, 252, 263, 254, 255, 102, 103, 0, 0, 264, 257, 106]), (11, [96, 251, 96, 0, 252, 265, 254, 101, 102, 103, 0, 0, 266, 257, 106]), (11, [267, 97, 267, 0, 98, 268, 100, 101, 102, 269, 0, 0, 270, 105, 271]), (9, [114, 272, 0, 0, 273, 273, 274, 56, 160, 0, 273, 275, 273, 273, 273]), (0, [0, 276, 0, 277, 278, 279, 280, 281, 148, 0, 57, 68, 282, 283, 284]), (5, [58, 0, 230, 285, 231, 0, 232, 233, 234, 63, 231, 236, 231, 231, 0]), (6, [0, 237, 238, 286, 237, 237, 0, 0, 59, 61, 237, 240, 237, 237, 237]), (7, [287, 60, 0, 288, 289, 290, 291, 0, 0, 290, 290, 292, 290, 289, 290]), (11, [293, 108, 293, 0, 109, 294, 110, 111, 295, 296, 0, 0, 297, 113, 298]), (11, [299, 108, 299, 0, 109, 300, 110, 301, 302, 62, 0, 0, 303, 113, 304]), (8, [0, 175, 0, 103, 175, 221, 190, 221, 0, 221, 221, 222, 221, 175, 221]), (6, [0, 237, 238, 286, 237, 237, 0, 0, 64, 66, 237, 240, 237, 237, 237])]
private def br_2 : List (Nat × List Nat) := [(7, [287, 65, 0, 288, 289, 290, 291, 0, 0, 290, 290, 292, 290, 289, 290]), (11, [293, 108, 293, 0, 109, 305, 110, 111, 295, 296, 0, 0, 306, 113, 307]), (11, [299, 108, 299, 0, 109, 308, 110, 301, 302, 67, 0, 0, 309, 113, 304]), (8, [0, 175, 0, 103, 175, 221, 190, 221, 0, 221, 221, 222, 221, 175, 221]), (2, [310, 311, 0, 0, 312, 313, 314, 315, 316, 313, 313, 0, 313, 317, 313]), (2, [70, 318, 0, 0, 318, 318, 318, 318, 318, 71, 318, 0, 318, 318, 318]), (8, [0, 319, 0, 320, 319, 319, 319, 319, 0, 321, 319, 320, 319, 319, 319]), (8, [0, 322, 0, 323, 322, 322, 322, 322, 0, 72, 322, 323, 322, 322, 322]), (9, [114, 324, 0, 0, 324, 324, 324, 324, 324, 0, 324, 73, 324, 324, 324]), (14, [0, 0, 90, 325, 326, 326, 191, 222, 327, 328, 326, 325, 326, 326, 0]), (4, [152, 329, 330, 152, 0, 0, 331, 332, 333, 152, 334, 335, 334, 0, 158])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(521, 32246), (16937, 15830), (777, 31990), (21033, 11734), (16905, 15862), (8729, 24038), (523, 15380), (15, 13328), (523, 15828), (523, 15764), (523, 15636), (15, 15376), (25113, 7654), (13, 30194), (13, 32242), (8731, 23588), (13, 29744), (8731, 24036), (8731, 23972), (8731, 23844), (13, 31792), (2053, 30202), (2055, 29752), (10263, 21544), (18469, 13786), (2117, 29752), (2181, 29752), (2309, 29752), (2565, 30202), (22565, 9690), (10247, 21560), (18437, 13818)]
private def lf_1 : List (Nat × Nat) := [(2053, 30714), (2055, 30264), (10263, 22056), (2117, 30264), (2181, 30264), (2309, 30264), (10247, 22072), (513, 32254), (13, 30706), (13, 32754), (585, 15380), (77, 13328), (585, 15764), (585, 15636), (77, 15376), (585, 31798), (77, 29746), (585, 32182), (585, 32054), (77, 31794), (2053, 29754), (10325, 21546), (18469, 13338), (2117, 29754), (2181, 29754), (2309, 29754), (2565, 29754), (22565, 9242), (10309, 21562), (18437, 13370), (585, 31796), (77, 29744)]
private def lf_2 : List (Nat × Nat) := [(585, 32180), (585, 32052), (77, 31792), (3, 15836), (73, 32310), (8273, 24110), (35, 15836), (65, 32318), (385, 32318), (257, 32510), (4131, 11740), (8257, 24126), (16385, 16382), (537, 24038), (585, 7188), (585, 7572), (585, 7444), (77, 5136), (77, 7184), (16921, 7654), (77, 30258), (769, 31998), (77, 32306), (577, 31804), (577, 29752), (539, 24036), (577, 32188), (577, 32060), (2053, 30266), (2071, 22056), (18469, 13850), (2117, 30266)]
private def lf_3 : List (Nat × Nat) := [(2181, 30266), (2309, 30266), (22565, 9754), (18437, 13882), (2565, 30194), (31, 22496), (31, 24544), (31, 30688), (897, 29752), (77, 30642), (77, 32690), (2055, 30712), (2071, 22504), (2087, 13784), (2117, 30650), (6183, 9688), (10247, 22520), (18437, 14330), (2133, 22058), (8223, 22496), (8223, 24544), (2133, 22442), (5, 30266), (2121, 30262), (8277, 22058), (16421, 13850), (69, 30266), (133, 30266), (261, 30266), (20517, 9754), (8261, 22074), (16389, 13882)]
private def lf_4 : List (Nat × Nat) := [(905, 15380), (141, 13328), (8985, 23782), (141, 15376), (8793, 23590), (141, 29746), (8793, 23974), (8793, 23846), (141, 31794), (141, 29744), (141, 31792), (8281, 24102), (8273, 24494), (65, 32702), (8257, 24510), (141, 30258), (141, 32306), (8285, 22434), (8223, 22432), (8223, 24480), (10329, 22054), (515, 32188), (8723, 23980), (547, 15772), (4643, 11676), (8707, 23996), (16897, 15870), (8731, 7204), (141, 13360), (8731, 7652), (8731, 7588), (8731, 7460)]
private def lf_5 : List (Nat × Nat) := [(141, 13872), (141, 15408), (141, 29810), (9113, 23654), (141, 30322), (141, 31858), (2053, 29818), (2085, 13402), (2181, 29818), (2309, 29818), (2565, 29818), (6181, 9306), (18437, 13434), (141, 30066), (141, 30578), (141, 32114), (2055, 30136), (10263, 21928), (2085, 13786), (2117, 30136), (2181, 30074), (6181, 9690), (10247, 21944), (2085, 13778), (6181, 9682), (18437, 13810), (18469, 13402), (22565, 9306), (2087, 13720), (6183, 9624), (2087, 13712), (6183, 9616)]
private def lf_6 : List (Nat × Nat) := [(2053, 29752), (2595, 13724), (2565, 29752), (6691, 9628), (18945, 13822), (515, 15772), (141, 30256), (577, 15772), (141, 32304), (3, 32700), (8219, 24484), (8211, 24492), (35, 15772), (65, 32700), (385, 32316), (4131, 11676), (8195, 24508), (16385, 15870), (897, 13368), (897, 29818), (641, 32126), (649, 32118), (8857, 23910), (8223, 22176), (8223, 22240), (8223, 24224), (2053, 30458), (2085, 13522), (2309, 30458), (2565, 29938), (6181, 9426), (18437, 13554)]
private def lf_7 : List (Nat × Nat) := [(2053, 30330), (2085, 13914), (2181, 30330), (2309, 30330), (6181, 9818), (18437, 13946), (2597, 13522), (6693, 9426), (18437, 14074), (18469, 13914), (22565, 9818), (5, 30264), (7, 30264), (8215, 22056), (10267, 22436), (69, 30264), (133, 30264), (261, 30264), (8199, 22072), (2569, 30198), (5, 30194), (5, 32250), (5, 32762), (517, 30194), (517, 32250), (2061, 30706), (517, 31800), (517, 29744), (8223, 24352), (8223, 24096), (25129, 7638), (8715, 7188)]
private def lf_8 : List (Nat × Nat) := [(8715, 7636), (8715, 7572), (793, 23782), (8207, 5136), (8207, 7184)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 75 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 75
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 2 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 6

private def g_s2 : Graph := extend g_s1 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 9 (extend g_s2 1 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 12 (extend g_s3 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 27 (extend g_s3 0 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 3) (b := 15836) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 73) (b := 32310) sub' (by decide)
  · exact good_sound (a := 8273) (b := 24110) sub' (by decide)
  · exact good_sound (a := 35) (b := 15836) sub' (by decide)
  · exact good_sound (a := 65) (b := 32318) sub' (by decide)
  · exact good_sound (a := 385) (b := 32318) sub' (by decide)
  · exact good_sound (a := 257) (b := 32510) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 12 _ sub' cert_3
  · exact sound deg 2 27 _ sub' cert_4
  · exact good_sound (a := 4131) (b := 11740) sub' (by decide)
  · exact good_sound (a := 8257) (b := 24126) sub' (by decide)
  · exact good_sound (a := 16385) (b := 16382) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 585) (b := 31798) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_2
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 585) (b := 32182) sub' (by decide)
  · exact good_sound (a := 585) (b := 32054) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)
  · exact good_sound (a := 77) (b := 31794) sub' (by decide)
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)
  · exact good_sound (a := 77) (b := 29746) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 585) (b := 15380) sub' (by decide)
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact good_sound (a := 77) (b := 13328) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 585) (b := 15764) sub' (by decide)
  · exact good_sound (a := 585) (b := 15636) sub' (by decide)
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact good_sound (a := 77) (b := 13328) sub' (by decide)
  · exact good_sound (a := 77) (b := 15376) sub' (by decide)
  · exact good_sound (a := 77) (b := 13328) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25113) (b := 7654) sub' (by decide)

private def g_s4 : Graph := extend g_0 3 7

private def g_s5 : Graph := extend g_s4 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 30 (extend g_s5 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 32 (extend g_s5 1 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 8793) (b := 23590) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_5
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8793) (b := 23974) sub' (by decide)
  · exact good_sound (a := 8793) (b := 23846) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_6
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)
  · exact good_sound (a := 141) (b := 31794) sub' (by decide)
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)
  · exact good_sound (a := 141) (b := 29746) sub' (by decide)

private def g_s6 : Graph := extend g_s4 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 42 (extend g_s6 14 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 56 (extend g_s7 9 7) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 32254) sub' (by decide)
  · exact good_sound (a := 515) (b := 15772) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)
  · exact good_sound (a := 577) (b := 15772) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_8
  · exact good_sound (a := 769) (b := 31998) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)
  · exact good_sound (a := 141) (b := 32304) sub' (by decide)
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)
  · exact good_sound (a := 141) (b := 30256) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8731) (b := 23588) sub' (by decide)
  · exact sound deg 6 42 _ sub' cert_7
  · exact good_sound (a := 141) (b := 29744) sub' (by decide)
  · exact good_sound (a := 141) (b := 29744) sub' (by decide)
  · exact good_sound (a := 8731) (b := 24036) sub' (by decide)
  · exact good_sound (a := 8731) (b := 23972) sub' (by decide)
  · exact good_sound (a := 8731) (b := 23844) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 141) (b := 29744) sub' (by decide)
  · exact good_sound (a := 141) (b := 31792) sub' (by decide)
  · exact good_sound (a := 141) (b := 29744) sub' (by decide)
  · exact good_sound (a := 141) (b := 29744) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 905) (b := 15380) sub' (by decide)
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact good_sound (a := 141) (b := 13328) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 8985) (b := 23782) sub' (by decide)
  · exact good_sound (a := 8729) (b := 24038) sub' (by decide)
  · exact good_sound (a := 141) (b := 13328) sub' (by decide)
  · exact good_sound (a := 141) (b := 15376) sub' (by decide)
  · exact good_sound (a := 141) (b := 13328) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25113) (b := 7654) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 69 (extend g_0 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 74 (extend g_0 3 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 521) (b := 32246) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 4 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16937) (b := 15830) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 777) (b := 31990) sub' (by decide)
  · exact good_sound (a := 521) (b := 32246) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 69 _ sub' cert_9
  · exact good_sound (a := 21033) (b := 11734) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_10
  · exact good_sound (a := 16905) (b := 15862) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29929

theorem PEqualNP.Outside.L_lib_29929 : let N : List (List ℕ) := [[2, 9], [0, 6], [3, 11], [4, 10], [5, 13], [1, 14], [0, 7], [2, 8], [0, 2], [2, 3], [4, 12], [3, 10], [4, 5], [1, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29929.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
