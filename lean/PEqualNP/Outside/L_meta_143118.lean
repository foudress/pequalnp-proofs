import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143118_aux

theorem PEqualNP.Outside.L_meta_143118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462577256890282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143118_aux.witness, PEqualNP.Outside.L_meta_143118_aux.basis, by decide, ?_⟩
  decide +kernel
