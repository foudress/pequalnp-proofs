import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158315_aux

theorem PEqualNP.Outside.L_meta_158315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828798348569122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158315_aux.witness, PEqualNP.Outside.L_meta_158315_aux.basis, by decide, ?_⟩
  decide +kernel
