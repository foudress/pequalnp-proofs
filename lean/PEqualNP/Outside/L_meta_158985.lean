import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158985_aux

theorem PEqualNP.Outside.L_meta_158985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259541573517967360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158985_aux.witness, PEqualNP.Outside.L_meta_158985_aux.basis, by decide, ?_⟩
  decide +kernel
