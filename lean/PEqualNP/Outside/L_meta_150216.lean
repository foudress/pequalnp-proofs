import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150216_aux

theorem PEqualNP.Outside.L_meta_150216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361392020847857166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150216_aux.witness, PEqualNP.Outside.L_meta_150216_aux.basis, by decide, ?_⟩
  decide +kernel
