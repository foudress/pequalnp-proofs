import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165973_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165973_aux

theorem PEqualNP.Outside.L_meta_165973 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556080807116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165973_aux.witness, PEqualNP.Outside.L_meta_165973_aux.basis, by decide, ?_⟩
  decide +kernel
