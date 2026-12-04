import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16523_aux

theorem PEqualNP.Outside.L_lib_16523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531883973482315712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16523_aux.witness, PEqualNP.Outside.L_lib_16523_aux.basis, by decide, ?_⟩
  decide +kernel
