import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16488_aux

theorem PEqualNP.Outside.L_lib_16488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17014859031248678831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16488_aux.witness, PEqualNP.Outside.L_lib_16488_aux.basis, by decide, ?_⟩
  decide +kernel
