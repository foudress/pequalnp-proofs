import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16576_aux

theorem PEqualNP.Outside.L_lib_16576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408221974280142847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16576_aux.witness, PEqualNP.Outside.L_lib_16576_aux.basis, by decide, ?_⟩
  decide +kernel
