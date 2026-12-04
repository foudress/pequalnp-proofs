import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16785_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16785_aux

theorem PEqualNP.Outside.L_lib_16785 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080313031083035306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16785_aux.witness, PEqualNP.Outside.L_lib_16785_aux.basis, by decide, ?_⟩
  decide +kernel
