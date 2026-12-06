import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31111

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 32 ∧ q 0 = 36 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 40).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 40) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 40 ∧ st.testBit v = true}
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
  a.testBit 32 && b.testBit 36 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 32 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 36 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [3, 0, 0, 3, 3, 3, 3, 3, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 3, 3, 3, 3]), (10, [0, 29, 0, 30, 31, 32, 33, 34, 35, 36, 0, 2, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 29, 57, 58, 59, 60, 61, 62, 63]), (2, [64, 65, 0, 66, 67, 68, 69, 70, 71, 64, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 65, 92, 93, 94, 64, 95, 96, 97])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4294971398, 1030792152057), (4294971398, 1030792153081), (4294971398, 1095216655353), (4294971398, 1095216653305), (4294971398, 1095216645113), (4294971398, 1095216628729), (4294971398, 1095216595961), (4294971398, 1095216530425), (4294971398, 1095216399353), (4294971398, 1095216137209), (4294971398, 1095215612921), (4294971398, 1095214564345), (4294971398, 1095212467193), (4294971398, 1095208272889), (4294971398, 1095199884281), (4294971398, 1095183107065), (4294971398, 1095149552633), (4294971398, 1095082443769), (4294971398, 1094948226041), (4294971398, 1094679790585), (4294971398, 1094142919673), (4294971398, 1093069177849), (12884902649, 1032939633670), (4294971398, 1090921694201), (4294971398, 1082331759609), (4294971398, 1065151890425), (4294968322, 1095216659453), (4294968330, 1095216659445), (4294968658, 1095216659117), (4294968354, 1095216659421), (4294968514, 1095216658461), (4294968450, 1095216659325)]
private def lf_1 : List (Nat × Nat) := [(4294968578, 1095216659197), (4294968834, 1095216658941), (4294972418, 1095216655357), (4294992898, 1030792154109), (4294984706, 1095216643069), (4295066626, 1030792166397), (4295033858, 1095216593917), (4295361538, 1030792215549), (4295230466, 1095216397309), (4296541186, 1030792412157), (4296016898, 1095215610877), (4301259778, 1030793198589), (4299162626, 1095212465149), (4320134146, 1030796344317), (4311745538, 1095199882237), (4395631618, 1030808927229), (4362077186, 1095149550589), (4697621506, 1030859258877), (4563403778, 1094948223997), (5905581058, 1031060585469), (5368710146, 1094142917629), (6442451970, 1031865891837), (30064772098, 1035087117309), (21474837506, 1078036790269), (725849474050, 373662153725), (12884903965, 1030792152066), (691489735682, 408021892093), (279172875266, 820338752509), (554050782210, 545460845565), (4294974466, 1030792152061), (4294967302, 1095216657401), (4294967310, 1095216657393)]
private def lf_2 : List (Nat × Nat) := [(4294967318, 1095216657385), (4294967334, 1095216657369), (4294967366, 1095216657337), (4294967430, 1095216657273), (4294967558, 1095216657145), (4294968326, 1095216657401), (4294974466, 1095216653309), (4294983686, 1095216641017), (4295065606, 1030792164345), (4295032838, 1095216591865), (4295360518, 1030792213497), (4295229446, 1095216395257), (4296540166, 1030792410105), (4296015878, 1095215608825), (4301258758, 1030793196537), (4299161606, 1095212463097), (4320133126, 1030796342265), (4311744518, 1095199880185), (4395630598, 1030808925177), (4362076166, 1095149548537), (4697620486, 1030859256825), (4563402758, 1094948221945), (5905580038, 1031060583417), (5368709126, 1094142915577), (6442450950, 1031865889785), (30064771078, 1035087115257), (21474836486, 1078036788217), (725849473030, 373662151673), (691489734662, 408021890041), (279172874246, 820338750457), (554050781190, 545460843513)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (40, []) = entry at hc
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31111

theorem PEqualNP.Outside.L_lib_31111 : let N : List (List ℕ) := [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31111.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
