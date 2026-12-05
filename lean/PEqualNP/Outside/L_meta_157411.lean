import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157411_aux

theorem PEqualNP.Outside.L_meta_157411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073700638464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157411_aux.witness, PEqualNP.Outside.L_meta_157411_aux.basis, by decide, ?_⟩
  decide +kernel
