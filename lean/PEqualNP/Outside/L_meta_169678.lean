import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169678_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [12, 4]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169678_aux

theorem PEqualNP.Outside.L_meta_169678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686480476930048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169678_aux.witness, PEqualNP.Outside.L_meta_169678_aux.basis, by decide, ?_⟩
  decide +kernel
