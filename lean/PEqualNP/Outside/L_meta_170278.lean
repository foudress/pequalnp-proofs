import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170278_aux

theorem PEqualNP.Outside.L_meta_170278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707387293552720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170278_aux.witness, PEqualNP.Outside.L_meta_170278_aux.basis, by decide, ?_⟩
  decide +kernel
