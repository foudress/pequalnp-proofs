import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [14, 0]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16543_aux

theorem PEqualNP.Outside.L_lib_16543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446672878199811630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16543_aux.witness, PEqualNP.Outside.L_lib_16543_aux.basis, by decide, ?_⟩
  decide +kernel
