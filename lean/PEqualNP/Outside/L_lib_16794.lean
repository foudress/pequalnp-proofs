import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16794_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16794_aux

theorem PEqualNP.Outside.L_lib_16794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5783874025914909896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16794_aux.witness, PEqualNP.Outside.L_lib_16794_aux.basis, by decide, ?_⟩
  decide +kernel
