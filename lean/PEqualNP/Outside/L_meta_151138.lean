import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151138_aux

theorem PEqualNP.Outside.L_meta_151138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735243122046967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151138_aux.witness, PEqualNP.Outside.L_meta_151138_aux.basis, by decide, ?_⟩
  decide +kernel
