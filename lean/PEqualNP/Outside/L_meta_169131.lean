import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169131_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169131_aux

theorem PEqualNP.Outside.L_meta_169131 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524365962245046272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169131_aux.witness, PEqualNP.Outside.L_meta_169131_aux.basis, by decide, ?_⟩
  decide +kernel
