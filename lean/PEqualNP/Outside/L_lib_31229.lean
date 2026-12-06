import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31229

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(31, [0, 0, 8, 9, 10, 11, 12, 1, 2, 13, 14, 15, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0]), (1, [17, 0, 0, 18, 19, 20, 21, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]), (7, [46, 47, 0, 48, 49, 47, 50, 0, 0, 3, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72]), (8, [0, 73, 74, 75, 76, 73, 77, 73, 0, 0, 4, 78, 79, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]), (9, [98, 99, 0, 100, 101, 99, 102, 99, 103, 0, 0, 5, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123]), (10, [0, 124, 125, 126, 127, 124, 128, 124, 124, 129, 0, 0, 6, 125, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147]), (11, [148, 149, 0, 150, 151, 149, 152, 149, 149, 149, 153, 0, 0, 7, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171]), (12, [0, 172, 173, 174, 175, 172, 176, 172, 172, 172, 172, 177, 0, 0, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(419, 4294959108), (419, 4294959132), (419, 4294959124), (4294951012, 16267), (419, 4294959172), (419, 4294966788), (419, 4294966276), (419, 4294965252), (419, 4294963204), (35, 4294967172), (42, 4294967172), (50, 4294967172), (34, 4294967197), (98, 4294967197), (291, 4294959236), (1571, 4294959236), (1059, 4294960004), (6179, 4294960004), (4131, 4294963076), (4294951140, 8203), (49186, 8221), (32802, 24605), (196642, 24605), (131106, 122909), (786466, 122909), (524322, 516125), (3145762, 516125), (2097186, 2088989), (12582946, 2088989), (8388642, 8380445), (50331682, 8380445), (33554466, 33546269)]
private def lf_1 : List (Nat × Nat) := [(201326626, 33546269), (134217762, 134209565), (805306402, 134209565), (536870946, 536862749), (3221225506, 536862749), (2147483682, 2147475485), (163, 4294967044), (162, 4294967069), (170, 4294967044), (178, 4294967044), (226, 4294967069), (1187, 4294959876), (6307, 4294959876), (4259, 4294962948), (4294951780, 8331), (49314, 8221), (32930, 24605), (196770, 24605), (131234, 122909), (786594, 122909), (524450, 516125), (3145890, 516125), (2097314, 2088989), (12583074, 2088989), (8388770, 8380445), (50331810, 8380445), (33554594, 33546269), (201326754, 33546269), (134217890, 134209565), (805306530, 134209565), (536871074, 536862749), (3221225634, 536862749)]
private def lf_2 : List (Nat × Nat) := [(2147483810, 2147475485), (418, 4294959133), (1699, 4294959364), (1699, 4294959388), (1699, 4294959380), (482, 4294959133), (1699, 4294965508), (1699, 4294963460), (49570, 8221), (33186, 24605), (197026, 24605), (131490, 122909), (786850, 122909), (524706, 516125), (3146146, 516125), (2097570, 2088989), (12583330, 2088989), (8389026, 8380445), (50332066, 8380445), (33554850, 33546269), (201327010, 33546269), (134218146, 134209565), (805306786, 134209565), (536871330, 536862749), (3221225890, 536862749), (2147484066, 2147475485), (675, 4294966532), (674, 4294966557), (682, 4294966532), (690, 4294966532), (994, 4294959133), (930, 4294959133)]
private def lf_3 : List (Nat × Nat) := [(4771, 4294962436), (4294954340, 8843), (50082, 8221), (33698, 24605), (197538, 24605), (132002, 122909), (787362, 122909), (525218, 516125), (3146658, 516125), (2098082, 2088989), (12583842, 2088989), (8389538, 8380445), (50332578, 8380445), (33555362, 33546269), (201327522, 33546269), (134218658, 134209565), (805307298, 134209565), (536871842, 536862749), (3221226402, 536862749), (2147484578, 2147475485), (1442, 4294959133), (6819, 4294960388), (6819, 4294960412), (6819, 4294960404), (2018, 4294959133), (1954, 4294959133), (51106, 8221), (34722, 24605), (198562, 24605), (133026, 122909), (788386, 122909), (526242, 516125)]
private def lf_4 : List (Nat × Nat) := [(3147682, 516125), (2099106, 2088989), (12584866, 2088989), (8390562, 8380445), (50333602, 8380445), (33556386, 33546269), (201328546, 33546269), (134219682, 134209565), (805308322, 134209565), (536872866, 536862749), (3221227426, 536862749), (2147485602, 2147475485), (2723, 4294964484), (2978, 4294959133), (2730, 4294964484), (2738, 4294964484), (4066, 4294959133), (4002, 4294959133), (53154, 8221), (36770, 24605), (200610, 24605), (135074, 122909), (790434, 122909), (528290, 516125), (3149730, 516125), (2101154, 2088989), (12586914, 2088989), (8392610, 8380445), (50335650, 8380445), (33558434, 33546269), (201330594, 33546269), (134221730, 134209565)]
private def lf_5 : List (Nat × Nat) := [(805310370, 134209565), (536874914, 536862749), (3221229474, 536862749), (2147487650, 2147475485), (6050, 4294959133), (4294956388, 10891), (4294956412, 10883), (4294956404, 10891), (8162, 4294959133), (8098, 4294959133), (57250, 8221), (40866, 24605), (204706, 24605), (139170, 122909), (794530, 122909), (532386, 516125), (3153826, 516125), (2105250, 2088989), (12591010, 2088989), (8396706, 8380445), (50339746, 8380445), (33562530, 33546269), (201334690, 33546269), (134225826, 134209565), (805314466, 134209565), (536879010, 536862749), (3221233570, 536862749), (2147491746, 2147475485)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 31 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 31 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 7 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 32, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163) (b := 4294967044) sub' (by decide)
  · exact good_sound (a := 162) (b := 4294967069) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 170) (b := 4294967044) sub' (by decide)
  · exact good_sound (a := 178) (b := 4294967044) sub' (by decide)
  · exact good_sound (a := 162) (b := 4294967069) sub' (by decide)
  · exact good_sound (a := 226) (b := 4294967069) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 1187) (b := 4294959876) sub' (by decide)
  · exact good_sound (a := 6307) (b := 4294959876) sub' (by decide)
  · exact good_sound (a := 4259) (b := 4294962948) sub' (by decide)
  · exact good_sound (a := 4294951780) (b := 8331) sub' (by decide)
  · exact good_sound (a := 49314) (b := 8221) sub' (by decide)
  · exact good_sound (a := 32930) (b := 24605) sub' (by decide)
  · exact good_sound (a := 196770) (b := 24605) sub' (by decide)
  · exact good_sound (a := 131234) (b := 122909) sub' (by decide)
  · exact good_sound (a := 786594) (b := 122909) sub' (by decide)
  · exact good_sound (a := 524450) (b := 516125) sub' (by decide)
  · exact good_sound (a := 3145890) (b := 516125) sub' (by decide)
  · exact good_sound (a := 2097314) (b := 2088989) sub' (by decide)
  · exact good_sound (a := 12583074) (b := 2088989) sub' (by decide)
  · exact good_sound (a := 8388770) (b := 8380445) sub' (by decide)
  · exact good_sound (a := 50331810) (b := 8380445) sub' (by decide)
  · exact good_sound (a := 33554594) (b := 33546269) sub' (by decide)
  · exact good_sound (a := 201326754) (b := 33546269) sub' (by decide)
  · exact good_sound (a := 134217890) (b := 134209565) sub' (by decide)
  · exact good_sound (a := 805306530) (b := 134209565) sub' (by decide)
  · exact good_sound (a := 536871074) (b := 536862749) sub' (by decide)
  · exact good_sound (a := 3221225634) (b := 536862749) sub' (by decide)
  · exact good_sound (a := 2147483810) (b := 2147475485) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 32, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 31 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959132) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959124) sub' (by decide)
  · exact good_sound (a := 4294951012) (b := 16267) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959172) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 419) (b := 4294966788) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294966276) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294965252) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294963204) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact good_sound (a := 419) (b := 4294959108) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31229

theorem PEqualNP.Outside.L_lib_31229 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31229.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
