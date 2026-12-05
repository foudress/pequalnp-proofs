import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143984_aux

theorem PEqualNP.Outside.L_meta_143984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073351637674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143984_aux.witness, PEqualNP.Outside.L_meta_143984_aux.basis, by decide, ?_⟩
  decide +kernel
