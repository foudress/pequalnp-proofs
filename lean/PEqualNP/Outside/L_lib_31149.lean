import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31149

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 21 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(24, [0, 0, 7, 1, 8, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 8, 3, 4, 18, 8, 6, 8, 8, 0]), (1, [19, 0, 0, 0, 20, 21, 20, 19, 19, 22, 23, 24, 25, 26, 27, 28, 20, 29, 30, 31, 20, 19, 20, 20, 32]), (19, [33, 34, 35, 36, 0, 0, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 36, 36, 36, 0, 47, 48, 49, 50, 51]), (3, [52, 53, 54, 0, 0, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 0, 67, 68, 69, 70, 71, 72, 73]), (17, [74, 75, 76, 77, 0, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 77, 0, 0, 5, 89, 90, 91, 92, 93]), (19, [94, 34, 95, 96, 0, 0, 37, 97, 98, 99, 100, 42, 43, 44, 45, 46, 96, 96, 36, 0, 47, 101, 49, 50, 102]), (5, [103, 104, 105, 106, 106, 0, 0, 107, 108, 109, 110, 111, 112, 113, 114, 115, 106, 116, 117, 118, 119, 0, 120, 121, 122])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(30475860, 3015083), (30474320, 3080111), (30476244, 3014699), (30476116, 3014827), (30475856, 3015087), (30475344, 3015599), (30480464, 3015599), (30478416, 3018671), (30498896, 3018671), (30490704, 3030959), (30507088, 3030959), (30998608, 2555823), (29425784, 2097539), (13697106, 3080109), (30474328, 2097571), (13698642, 3015085), (13698130, 3015597), (13703250, 3015597), (13701202, 3018669), (13721682, 3018669), (13713490, 3030957), (13729874, 3030957), (30474328, 3015075), (30474328, 2884003), (30474328, 2621859), (30474322, 3080109), (983051, 31457376), (983050, 32538613), (983052, 31457376), (983048, 32538615), (13566026, 3178421), (983178, 31457376)]
private def lf_1 : List (Nat × Nat) := [(983306, 31457376), (983560, 31457376), (986120, 31457376), (985096, 32507895), (995336, 32507895), (991240, 32514039), (1032200, 32514039), (1015816, 32538615), (14614602, 2129845), (29425776, 3080079), (13565962, 3178485), (9371658, 7372789), (17760266, 7372789), (65547, 33423472), (65546, 33456117), (65548, 33423472), (30605392, 2162607), (12648522, 3178421), (65674, 33423472), (65802, 33423472), (66056, 33423472), (68616, 33423472), (67592, 33425399), (77832, 33425399), (73736, 33431543), (114696, 33431543), (98312, 33456119), (65544, 33456119), (30605392, 2949039), (30605392, 2686895), (13697098, 2129845), (29556848, 2162575)]
private def lf_2 : List (Nat × Nat) := [(12648458, 3178485), (8454154, 7372789), (16842762, 7372789), (196619, 33292400), (196618, 33325045), (196620, 33292400), (196616, 33325047), (31260752, 2293679), (12779594, 3178421), (196746, 33292400), (196874, 33292400), (197128, 33292400), (199688, 33292400), (198664, 33294327), (208904, 33294327), (204808, 33300471), (245768, 33300471), (229384, 33325047), (13828170, 2129845), (29687920, 2293647), (12779530, 3178485), (8585226, 7372789), (16973834, 7372789), (720907, 31719520), (720908, 31719520), (720904, 32800759), (721034, 31719520), (721162, 31719520), (721416, 31719520), (723976, 31719520), (29687920, 2817935), (17760264, 15761399)]
private def lf_3 : List (Nat × Nat) := [(65595, 31457344), (65594, 31457344), (65596, 31457344), (65592, 31457344), (65722, 31457344), (65850, 31457344), (66104, 31457344), (66616, 31457344), (67640, 31457344), (69688, 31457344), (73784, 31457344), (81976, 31457344), (98360, 31457344), (196664, 31457344), (327736, 31457344), (589880, 31457344), (1114168, 31457344), (13041706, 3178453), (8847402, 7372757), (17236010, 7372757)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31149

theorem PEqualNP.Outside.L_lib_31149 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 17], [5, 20], [6, 21], [0, 22], [1, 8], [1, 2], [3, 10], [4, 11], [3, 12], [4, 13], [3, 14], [4, 15], [3, 16], [3, 4], [4, 18], [5, 19], [4, 5], [5, 6], [0, 6], [0, 23], [1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31149.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
