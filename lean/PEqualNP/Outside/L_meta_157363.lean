import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157363_aux

theorem PEqualNP.Outside.L_meta_157363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201948296699743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157363_aux.witness, PEqualNP.Outside.L_meta_157363_aux.basis, by decide, ?_⟩
  decide +kernel
