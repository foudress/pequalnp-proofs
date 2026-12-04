import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147236_aux

theorem PEqualNP.Outside.L_meta_147236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (36029484222120096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147236_aux.witness, PEqualNP.Outside.L_meta_147236_aux.basis, by decide, ?_⟩
  decide +kernel
