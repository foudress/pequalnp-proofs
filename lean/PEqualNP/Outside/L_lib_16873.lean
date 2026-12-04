import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16873_aux

theorem PEqualNP.Outside.L_lib_16873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18083359904274296591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16873_aux.witness, PEqualNP.Outside.L_lib_16873_aux.basis, by decide, ?_⟩
  decide +kernel
