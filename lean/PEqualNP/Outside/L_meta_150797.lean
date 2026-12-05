import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150797_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150797_aux

theorem PEqualNP.Outside.L_meta_150797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750700551471359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150797_aux.witness, PEqualNP.Outside.L_meta_150797_aux.basis, by decide, ?_⟩
  decide +kernel
