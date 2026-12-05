import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149476_aux

theorem PEqualNP.Outside.L_meta_149476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432969185875136463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149476_aux.witness, PEqualNP.Outside.L_meta_149476_aux.basis, by decide, ?_⟩
  decide +kernel
