import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16800_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16800_aux

theorem PEqualNP.Outside.L_lib_16800 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301791010653933567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16800_aux.witness, PEqualNP.Outside.L_lib_16800_aux.basis, by decide, ?_⟩
  decide +kernel
