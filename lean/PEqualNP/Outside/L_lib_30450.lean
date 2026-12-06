import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30450

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 7], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 17 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 12, 7, 13, 0, 0, 14, 10, 15, 16, 17, 13, 18, 19, 20, 0, 21, 11, 22]), (7, [2, 23, 24, 25, 24, 24, 26, 0, 0, 27, 28, 24, 29, 24, 30, 25, 31, 0, 32]), (5, [3, 33, 34, 33, 34, 0, 0, 0, 33, 35, 36, 34, 33, 34, 37, 33, 38, 33, 33]), (17, [0, 39, 40, 41, 42, 43, 44, 45, 0, 46, 47, 4, 48, 49, 50, 51, 52, 0, 53]), (12, [5, 54, 0, 0, 55, 56, 57, 58, 54, 59, 60, 61, 0, 62, 63, 6, 64, 54, 54]), (18, [0, 0, 65, 65, 65, 65, 66, 67, 68, 69, 70, 65, 71, 65, 72, 73, 74, 68, 0]), (3, [75, 76, 77, 0, 0, 78, 79, 80, 76, 81, 82, 83, 76, 77, 84, 0, 85, 76, 76]), (10, [86, 0, 0, 87, 88, 89, 90, 91, 86, 86, 0, 8, 92, 93, 94, 95, 96, 86, 86]), (12, [97, 97, 0, 0, 98, 99, 100, 101, 97, 97, 97, 61, 0, 102, 103, 9, 104, 97, 97]), (3, [75, 105, 77, 0, 0, 106, 107, 108, 109, 81, 82, 83, 110, 77, 84, 0, 111, 112, 113]), (5, [114, 115, 116, 117, 116, 0, 0, 0, 118, 119, 120, 116, 121, 116, 122, 117, 123, 124, 125]), (7, [126, 23, 24, 25, 24, 24, 26, 0, 0, 27, 28, 24, 29, 24, 30, 25, 31, 0, 32])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34826, 485365), (34824, 489463), (297290, 222901), (297226, 222965), (35338, 484853), (35850, 484341), (38920, 485365), (43016, 481271), (51208, 473079), (362826, 157365), (296970, 223221), (34986, 485205), (10420, 431883), (34984, 489303), (10484, 431883), (10996, 431371), (11508, 430859), (39080, 485205), (26868, 431883), (76020, 431883), (297130, 223061), (76501, 430378), (10292, 431883), (10804, 431371), (11316, 430859), (26676, 431883), (75828, 431883), (76629, 168106), (35339, 221428), (76629, 164008), (43533, 196848), (76637, 131232)]
private def lf_1 : List (Nat × Nat) := [(10813, 131264), (10813, 131200), (77141, 168618), (76629, 169130), (76629, 168104), (51725, 205040), (43533, 213232), (76637, 164000), (10813, 196800), (76629, 430250), (10813, 397570), (43533, 463346), (43533, 397794), (10813, 397762), (10813, 397698), (11325, 398082), (10813, 398594), (6144, 518141), (51725, 471538), (43533, 479730), (10813, 463298), (272892, 136707), (10813, 393664), (10813, 393600), (10813, 393472), (273404, 136195), (273916, 135683), (36363, 405876), (289276, 136707), (305660, 136707), (10813, 459200), (10765, 496114)]
private def lf_2 : List (Nat × Nat) := [(10805, 397578), (10252, 497651), (10797, 496082), (10805, 397770), (10893, 495986), (10764, 497139), (11276, 496627), (2056, 522231), (26636, 497651), (10805, 463306), (43020, 395009), (338262, 165545), (43020, 460785), (43020, 395233), (43020, 395201), (43020, 395137), (338262, 169641), (51212, 468977), (43020, 477169), (338270, 165537), (43020, 460769), (43020, 399107), (43020, 464883), (43020, 399331), (43020, 399299), (43020, 399235), (51212, 473075), (43020, 481267), (43020, 464867), (2058, 485365), (366930, 157357), (264522, 222901)]
private def lf_3 : List (Nat × Nat) := [(301426, 157325), (264458, 222965), (6152, 485365), (330058, 157365), (301554, 157197), (264202, 223221), (10805, 430474), (34858, 485333), (10292, 432011), (34856, 489431), (297258, 222933), (10804, 431499), (11316, 430987), (38952, 485333), (26676, 432011), (75828, 432011), (297354, 222773), (297002, 223189), (10997, 430346)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 6 1 (extend g_0 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 7 (extend g_0 15 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 10 (extend g_0 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_0 15 17) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 34826) (b := 485365) sub' (by decide)
  · exact sound deg 4 7 _ sub' cert_1
  · exact good_sound (a := 34824) (b := 489463) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297290) (b := 222901) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_2
  · exact good_sound (a := 297226) (b := 222965) sub' (by decide)
  · exact good_sound (a := 35338) (b := 484853) sub' (by decide)
  · exact good_sound (a := 35850) (b := 484341) sub' (by decide)
  · exact good_sound (a := 34824) (b := 489463) sub' (by decide)
  · exact good_sound (a := 38920) (b := 485365) sub' (by decide)
  · exact good_sound (a := 43016) (b := 481271) sub' (by decide)
  · exact good_sound (a := 51208) (b := 473079) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 362826) (b := 157365) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 296970) (b := 223221) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30450

theorem PEqualNP.Outside.L_lib_30450 : let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 7], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30450.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
