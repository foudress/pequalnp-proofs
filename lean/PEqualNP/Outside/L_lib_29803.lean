import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29803

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [96, 1, 97, 19, 0, 0, 42, 98, 99, 64, 77, 100, 0, 101]), (8, [102, 0, 0, 103, 2, 102, 102, 102, 0, 104, 105, 18, 102, 102]), (2, [106, 107, 0, 0, 3, 106, 106, 106, 106, 107, 107, 0, 106, 106]), (6, [0, 0, 108, 109, 110, 111, 0, 112, 113, 114, 115, 4, 111, 111]), (11, [116, 117, 118, 0, 0, 119, 120, 121, 122, 123, 124, 0, 5, 125]), (7, [126, 0, 6, 127, 12, 126, 126, 0, 0, 128, 129, 127, 126, 126]), (12, [130, 131, 131, 7, 131, 0, 0, 132, 133, 131, 131, 8, 0, 134]), (3, [135, 136, 137, 0, 0, 0, 138, 139, 140, 141, 142, 143, 144, 145]), (13, [0, 146, 147, 148, 9, 149, 0, 11, 150, 151, 152, 148, 149, 0]), (3, [153, 136, 137, 0, 0, 0, 138, 154, 155, 141, 142, 143, 156, 10]), (5, [157, 158, 159, 160, 161, 0, 0, 162, 163, 164, 165, 160, 166, 0]), (0, [0, 0, 167, 168, 169, 170, 170, 0, 171, 172, 173, 168, 170, 170]), (12, [130, 131, 131, 13, 131, 0, 0, 132, 133, 131, 131, 14, 0, 134]), (3, [135, 136, 137, 0, 0, 0, 138, 139, 174, 141, 142, 143, 144, 145]), (13, [0, 146, 147, 148, 15, 149, 0, 17, 175, 151, 152, 148, 149, 0]), (3, [153, 136, 137, 0, 0, 0, 138, 176, 174, 141, 142, 143, 156, 16]), (5, [157, 158, 159, 160, 161, 0, 0, 162, 177, 164, 165, 160, 166, 0]), (0, [0, 0, 167, 168, 178, 170, 170, 0, 179, 172, 173, 168, 170, 170]), (2, [106, 107, 0, 0, 180, 106, 106, 106, 106, 107, 107, 0, 106, 106]), (2, [181, 181, 0, 0, 20, 181, 181, 181, 181, 181, 181, 0, 181, 181]), (8, [182, 0, 0, 180, 21, 182, 182, 182, 0, 183, 184, 180, 182, 182]), (10, [185, 185, 0, 0, 186, 185, 185, 185, 185, 185, 0, 22, 185, 185]), (11, [116, 187, 118, 0, 0, 119, 188, 121, 122, 189, 190, 0, 23, 125]), (7, [191, 0, 24, 127, 33, 191, 191, 0, 0, 128, 129, 127, 191, 191]), (9, [192, 192, 0, 25, 193, 192, 192, 192, 192, 0, 0, 29, 192, 192]), (13, [0, 146, 147, 148, 26, 194, 0, 28, 195, 196, 152, 148, 194, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 154, 155, 198, 142, 143, 156, 27]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 202, 203, 165, 160, 204, 0]), (0, [0, 0, 205, 168, 169, 206, 206, 0, 171, 207, 173, 168, 206, 206]), (13, [0, 146, 147, 148, 30, 194, 0, 32, 195, 196, 152, 148, 194, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 154, 155, 198, 142, 143, 156, 31]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 202, 203, 165, 160, 204, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 205, 168, 169, 206, 206, 0, 171, 207, 173, 168, 206, 206]), (9, [192, 192, 0, 34, 208, 192, 192, 192, 192, 0, 0, 38, 192, 192]), (13, [0, 146, 147, 148, 35, 194, 0, 37, 175, 196, 152, 148, 194, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 176, 174, 198, 142, 143, 156, 36]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 177, 203, 165, 160, 204, 0]), (0, [0, 0, 205, 168, 178, 206, 206, 0, 179, 207, 173, 168, 206, 206]), (13, [0, 146, 147, 148, 39, 194, 0, 41, 175, 196, 152, 148, 194, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 176, 174, 198, 142, 143, 156, 40]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 177, 203, 165, 160, 204, 0]), (0, [0, 0, 205, 168, 178, 206, 206, 0, 179, 207, 173, 168, 206, 206]), (8, [209, 0, 0, 210, 43, 209, 56, 209, 0, 211, 212, 63, 209, 209]), (2, [213, 107, 0, 0, 44, 213, 107, 213, 213, 107, 107, 0, 107, 213]), (11, [116, 117, 118, 0, 0, 119, 214, 121, 122, 123, 124, 0, 45, 125]), (7, [215, 0, 46, 127, 50, 215, 54, 0, 0, 128, 129, 127, 215, 215]), (13, [0, 146, 147, 148, 47, 216, 0, 49, 150, 151, 152, 148, 216, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 154, 155, 141, 142, 143, 156, 48]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 163, 164, 165, 160, 217, 0]), (0, [0, 0, 167, 168, 169, 218, 219, 0, 171, 172, 173, 168, 219, 218]), (13, [0, 146, 147, 148, 51, 220, 0, 53, 175, 151, 152, 148, 220, 0]), (3, [153, 136, 137, 0, 0, 0, 197, 176, 174, 141, 142, 143, 156, 52]), (5, [199, 158, 159, 160, 200, 0, 0, 201, 177, 164, 165, 160, 221, 0]), (0, [0, 0, 167, 168, 178, 218, 222, 0, 179, 172, 173, 168, 222, 218]), (13, [0, 223, 224, 225, 225, 225, 0, 55, 226, 227, 228, 225, 220, 0]), (0, [0, 0, 167, 168, 178, 218, 229, 0, 179, 172, 173, 168, 229, 218]), (11, [116, 230, 118, 0, 0, 119, 57, 121, 122, 231, 232, 0, 60, 125]), (13, [0, 233, 234, 235, 235, 235, 0, 58, 59, 236, 237, 235, 216, 0]), (0, [0, 0, 238, 239, 178, 218, 240, 0, 241, 242, 243, 244, 240, 218]), (7, [245, 0, 246, 247, 175, 215, 245, 0, 0, 248, 249, 250, 245, 215]), (13, [0, 233, 234, 235, 235, 235, 0, 61, 62, 236, 237, 235, 216, 0]), (0, [0, 0, 238, 239, 178, 218, 240, 0, 241, 242, 243, 244, 240, 218]), (7, [245, 0, 246, 247, 175, 215, 245, 0, 0, 248, 249, 250, 245, 215]), (2, [213, 107, 0, 0, 180, 213, 107, 213, 213, 107, 107, 0, 107, 213])]
private def br_2 : List (Nat × List Nat) := [(1, [251, 0, 0, 252, 253, 251, 254, 251, 251, 0, 255, 65, 254, 251]), (2, [256, 256, 0, 0, 66, 256, 256, 256, 256, 70, 74, 0, 256, 256]), (6, [0, 0, 257, 258, 257, 259, 0, 260, 261, 257, 257, 67, 262, 259]), (8, [263, 0, 0, 180, 68, 263, 263, 263, 0, 183, 184, 180, 263, 263]), (10, [264, 265, 0, 0, 186, 69, 265, 266, 267, 265, 0, 268, 265, 269]), (3, [270, 271, 272, 0, 0, 0, 138, 273, 274, 141, 142, 143, 275, 276]), (6, [0, 0, 277, 258, 257, 259, 0, 278, 279, 277, 277, 71, 262, 259]), (8, [107, 0, 0, 107, 107, 107, 263, 107, 0, 72, 280, 107, 263, 107]), (10, [264, 281, 0, 0, 186, 73, 281, 266, 267, 281, 0, 268, 281, 269]), (3, [270, 282, 283, 0, 0, 0, 284, 273, 274, 285, 286, 287, 285, 276]), (6, [0, 0, 288, 258, 257, 259, 0, 289, 290, 277, 288, 75, 262, 259]), (8, [107, 0, 0, 107, 107, 107, 263, 107, 0, 76, 291, 107, 263, 107]), (9, [292, 293, 0, 294, 294, 292, 293, 292, 292, 0, 0, 294, 293, 292]), (9, [295, 295, 0, 296, 208, 295, 295, 295, 295, 0, 0, 78, 295, 295]), (1, [297, 0, 0, 298, 253, 297, 297, 297, 297, 0, 79, 87, 297, 297]), (2, [299, 299, 0, 0, 80, 299, 299, 299, 299, 299, 84, 0, 299, 299]), (6, [0, 0, 300, 301, 110, 302, 0, 303, 304, 305, 300, 81, 302, 302]), (8, [306, 0, 0, 180, 82, 306, 306, 306, 0, 307, 184, 180, 306, 306]), (10, [308, 265, 0, 0, 186, 83, 265, 309, 310, 265, 0, 311, 265, 312]), (3, [270, 313, 272, 0, 0, 0, 138, 273, 274, 314, 142, 143, 275, 276]), (8, [306, 0, 0, 107, 107, 306, 306, 306, 0, 292, 85, 107, 306, 306]), (10, [308, 281, 0, 0, 186, 86, 281, 309, 310, 281, 0, 311, 281, 312]), (3, [270, 315, 283, 0, 0, 0, 316, 273, 274, 317, 285, 287, 285, 276]), (2, [299, 299, 0, 0, 88, 299, 299, 299, 299, 299, 92, 0, 299, 299]), (6, [0, 0, 318, 301, 318, 302, 0, 319, 320, 257, 318, 89, 302, 302]), (8, [306, 0, 0, 180, 90, 306, 306, 306, 0, 307, 184, 180, 306, 306]), (10, [308, 265, 0, 0, 186, 91, 265, 309, 310, 265, 0, 311, 265, 312]), (3, [270, 321, 272, 0, 0, 0, 138, 273, 274, 314, 142, 143, 275, 276]), (6, [0, 0, 288, 301, 318, 302, 0, 289, 290, 277, 288, 93, 302, 302]), (8, [306, 0, 0, 107, 107, 306, 306, 306, 0, 292, 94, 107, 306, 306]), (10, [308, 281, 0, 0, 186, 95, 281, 309, 310, 281, 0, 311, 281, 312]), (3, [270, 322, 283, 0, 0, 0, 284, 273, 274, 317, 285, 287, 285, 276])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(2453, 13930), (2068, 14315), (2452, 13931), (2324, 14059), (2064, 14319), (10645, 5738), (2078, 12769), (2070, 12777), (2070, 14313), (2070, 13801), (3610, 12773), (10681, 5702), (11819, 4180), (2070, 12392), (10287, 4176), (2078, 12384), (10287, 4560), (10287, 4432), (2070, 13928), (2070, 13416), (2437, 13946), (2054, 12785), (2052, 14331), (10661, 5722), (2112, 14271), (2436, 13947), (2308, 14075), (2564, 12785), (3076, 12785), (10629, 5754), (2078, 12513), (10409, 5718)]
private def lf_1 : List (Nat × Nat) := [(11945, 4182), (11433, 4694), (2152, 6039), (2152, 5654), (2152, 6038), (2152, 5910), (2152, 14231), (2160, 6031), (2062, 12785), (2060, 12785), (2120, 14263), (2160, 6030), (3850, 12533), (2572, 12785), (3080, 13303), (2056, 14327), (2070, 4104), (2160, 14223), (10286, 4561), (10284, 4561), (10280, 6103), (2078, 12320), (12074, 4309), (10796, 4561), (11304, 5079), (2063, 12336), (2188, 12336), (2316, 12336), (10288, 6095), (10312, 6071), (2094, 4561), (2092, 4561)]
private def lf_2 : List (Nat × Nat) := [(2088, 6103), (10312, 5686), (10312, 6070), (3882, 4309), (2604, 4561), (3112, 5079), (2078, 4128), (11946, 4181), (10281, 5718), (10412, 4177), (2078, 12385), (10412, 4433), (11817, 4182), (11305, 4694), (2316, 12529), (10540, 4305), (2190, 12336), (2348, 4305), (10414, 4177), (10414, 4433), (10665, 5718), (2072, 14311), (2072, 12769), (12201, 4182), (11689, 4694), (2072, 14307), (10669, 5714), (2054, 12793), (2118, 12729), (2564, 12793), (3072, 13311), (2072, 12513)]
private def lf_3 : List (Nat × Nat) := [(2072, 13283), (10413, 4690), (2072, 12320), (11050, 4309), (10792, 4567), (2127, 12336), (2568, 12791), (10318, 4529), (10255, 4144), (10255, 4528), (2858, 4309), (2600, 4567), (2072, 4128), (10922, 4181), (2072, 12385), (10793, 4182), (10669, 4690), (2142, 12705), (2134, 12713), (2134, 14249), (2134, 13737), (3674, 12709), (2118, 12721), (2142, 12449), (2143, 12320), (2143, 4128), (2142, 12321), (10428, 4161), (2265, 12320), (2265, 4128), (10424, 4161), (10302, 4289)]
private def lf_4 : List (Nat × Nat) := [(10300, 4289), (10296, 4289), (10552, 4289), (10812, 4289), (11320, 4289), (10680, 4161), (2054, 12769), (2564, 12769), (3076, 12769), (10302, 4545), (10300, 4545), (10296, 4545), (10812, 4545), (11320, 4545), (2133, 14250), (2134, 12329), (10430, 4161), (10430, 4417), (2134, 13865), (2134, 13353), (2129, 14254), (10556, 4289), (2261, 14122), (2134, 12457), (2134, 13993), (2134, 13481), (2257, 14126), (2588, 12771), (2580, 12779), (10669, 4178), (10685, 4162), (2580, 13803)]
private def lf_5 : List (Nat × Nat) := [(3608, 12775), (10283, 5716), (2580, 12392), (2588, 12384), (10283, 6100), (10283, 5972), (10299, 4160), (2588, 12769), (3985, 12398), (10681, 5698), (3984, 12399), (3856, 12527), (3600, 12783), (12177, 4206), (2445, 13922), (2058, 14325), (2060, 14323), (2444, 13923), (2316, 14051), (10673, 5710), (10637, 5730), (10299, 5700), (10299, 6084), (10299, 5956), (11705, 4678), (10685, 5698), (2058, 14309), (2060, 14307), (2120, 14247), (10677, 5706), (3080, 13287), (2056, 14311)]
private def lf_6 : List (Nat × Nat) := [(10299, 5188), (10299, 5572), (10299, 5444), (2580, 13801), (11193, 5190), (10685, 4674), (2584, 13799), (3096, 13283), (3092, 13291), (3096, 12771), (3092, 12779), (3096, 13287), (10795, 5204), (3092, 12392), (3096, 12384), (10795, 5588), (10795, 5460), (11307, 4692), (3096, 12769), (11177, 5206), (3473, 12910), (3472, 12911), (3344, 13039), (3088, 13295), (11665, 4718), (2062, 13809), (2568, 13815), (2062, 13793), (2126, 13729), (2568, 13799), (10283, 5204), (10283, 5588)]
private def lf_7 : List (Nat × Nat) := [(10283, 5460), (2058, 13813), (2058, 13797)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 96 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 96
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 8 4

private def g_s3 : Graph := extend g_s2 2 4

private def g_s4 : Graph := extend g_s3 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 11 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact good_sound (a := 2054) (b := 12785) sub' (by decide)
  · exact good_sound (a := 2052) (b := 14331) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10661) (b := 5722) sub' (by decide)
  · exact good_sound (a := 2112) (b := 14271) sub' (by decide)
  · exact good_sound (a := 2436) (b := 13947) sub' (by decide)
  · exact good_sound (a := 2308) (b := 14075) sub' (by decide)
  · exact good_sound (a := 2564) (b := 12785) sub' (by decide)
  · exact good_sound (a := 3076) (b := 12785) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 10629) (b := 5754) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11819) (b := 4180) sub' (by decide)
  · exact good_sound (a := 2070) (b := 12392) sub' (by decide)
  · exact good_sound (a := 10287) (b := 4176) sub' (by decide)
  · exact good_sound (a := 2078) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10287) (b := 4560) sub' (by decide)
  · exact good_sound (a := 10287) (b := 4432) sub' (by decide)
  · exact good_sound (a := 2070) (b := 13928) sub' (by decide)
  · exact good_sound (a := 2070) (b := 13416) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2078) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2078) (b := 12384) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)
  · exact good_sound (a := 3610) (b := 12773) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 18 (extend g_s1 8 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2070) (b := 12777) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2070) (b := 14313) sub' (by decide)
  · exact good_sound (a := 2070) (b := 13801) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_1
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2078) (b := 12769) sub' (by decide)

private def g_s5 : Graph := extend g_0 4 3

private def g_s6 : Graph := extend g_s5 2 4

private def g_s7 : Graph := extend g_s6 8 4

private def g_s8 : Graph := extend g_s7 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 23 (extend g_s8 11 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 13946) sub' (by decide)
  · exact good_sound (a := 2054) (b := 12793) sub' (by decide)
  · exact good_sound (a := 2052) (b := 14331) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10661) (b := 5722) sub' (by decide)
  · exact good_sound (a := 2118) (b := 12729) sub' (by decide)
  · exact good_sound (a := 2436) (b := 13947) sub' (by decide)
  · exact good_sound (a := 2308) (b := 14075) sub' (by decide)
  · exact good_sound (a := 2564) (b := 12793) sub' (by decide)
  · exact good_sound (a := 3072) (b := 13311) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 23 _ sub' cert_2
  · exact good_sound (a := 10629) (b := 5754) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10669) (b := 5714) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact absurd rfl hne
  · exact node_8 deg sub'
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14307) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10665) (b := 5718) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12201) (b := 4182) sub' (by decide)
  · exact good_sound (a := 11689) (b := 4694) sub' (by decide)
  · exact good_sound (a := 10665) (b := 5718) sub' (by decide)
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)
  · exact good_sound (a := 2072) (b := 12769) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)
  · exact good_sound (a := 2072) (b := 14311) sub' (by decide)

private def g_s9 : Graph := extend g_0 4 6

private def g_s10 : Graph := extend g_s9 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 44 (extend g_s10 2 4) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3674) (b := 12709) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 44 _ sub' cert_3
  · exact good_sound (a := 3674) (b := 12709) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact good_sound (a := 3674) (b := 12709) sub' (by decide)
  · exact good_sound (a := 3674) (b := 12709) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10681) (b := 5702) sub' (by decide)
  · exact good_sound (a := 3674) (b := 12709) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 56 (extend g_s9 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 63 (extend g_s9 8 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 12713) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)
  · exact sound deg 4 56 _ sub' cert_4
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2134) (b := 14249) sub' (by decide)
  · exact good_sound (a := 2134) (b := 13737) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_5
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)

private def g_s11 : Graph := extend g_0 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 65 (extend g_s11 1 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2588) (b := 12771) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2580) (b := 12779) sub' (by decide)
  · exact good_sound (a := 10669) (b := 4178) sub' (by decide)
  · exact good_sound (a := 2588) (b := 12771) sub' (by decide)
  · exact good_sound (a := 10685) (b := 4162) sub' (by decide)
  · exact good_sound (a := 2588) (b := 12771) sub' (by decide)
  · exact good_sound (a := 2588) (b := 12771) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2580) (b := 13803) sub' (by decide)
  · exact sound deg 6 65 _ sub' cert_6
  · exact good_sound (a := 10685) (b := 4162) sub' (by decide)
  · exact good_sound (a := 2588) (b := 12771) sub' (by decide)

private def g_s12 : Graph := extend g_0 4 10

private def g_s13 : Graph := extend g_s12 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 79 (extend g_s13 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 87 (extend g_s13 1 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3092) (b := 12779) sub' (by decide)
  · exact good_sound (a := 10669) (b := 4178) sub' (by decide)
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 79 _ sub' cert_7
  · exact sound deg 6 87 _ sub' cert_8
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)
  · exact good_sound (a := 3096) (b := 12771) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3092) (b := 13291) sub' (by decide)
  · exact good_sound (a := 10669) (b := 4690) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)
  · exact good_sound (a := 3096) (b := 13283) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 13930) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2068) (b := 14315) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 2452) (b := 13931) sub' (by decide)
  · exact good_sound (a := 2324) (b := 14059) sub' (by decide)
  · exact node_11 deg sub'
  · exact node_12 deg sub'
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10645) (b := 5738) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29803

theorem PEqualNP.Outside.L_lib_29803 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29803.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
