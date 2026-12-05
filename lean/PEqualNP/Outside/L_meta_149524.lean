import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149524_aux

theorem PEqualNP.Outside.L_meta_149524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3996724180559558519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149524_aux.witness, PEqualNP.Outside.L_meta_149524_aux.basis, by decide, ?_⟩
  decide +kernel
