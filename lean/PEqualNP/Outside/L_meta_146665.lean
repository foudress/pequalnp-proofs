import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146665_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146665_aux

theorem PEqualNP.Outside.L_meta_146665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691074064781056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146665_aux.witness, PEqualNP.Outside.L_meta_146665_aux.basis, by decide, ?_⟩
  decide +kernel
