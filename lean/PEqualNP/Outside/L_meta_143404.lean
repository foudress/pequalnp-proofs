import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [2, 2]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143404_aux

theorem PEqualNP.Outside.L_meta_143404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096141040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143404_aux.witness, PEqualNP.Outside.L_meta_143404_aux.basis, by decide, ?_⟩
  decide +kernel
