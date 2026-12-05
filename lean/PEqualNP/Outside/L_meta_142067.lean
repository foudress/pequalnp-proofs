import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142067_aux

theorem PEqualNP.Outside.L_meta_142067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1099494850815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142067_aux.witness, PEqualNP.Outside.L_meta_142067_aux.basis, by decide, ?_⟩
  decide +kernel
