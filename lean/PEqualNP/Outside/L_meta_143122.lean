import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 5]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143122_aux

theorem PEqualNP.Outside.L_meta_143122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072635858944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143122_aux.witness, PEqualNP.Outside.L_meta_143122_aux.basis, by decide, ?_⟩
  decide +kernel
