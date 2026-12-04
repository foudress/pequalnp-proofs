import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16372_aux

theorem PEqualNP.Outside.L_lib_16372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492433622784266239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16372_aux.witness, PEqualNP.Outside.L_lib_16372_aux.basis, by decide, ?_⟩
  decide +kernel
