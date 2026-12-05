import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140683_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140683_aux

theorem PEqualNP.Outside.L_meta_140683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297900026095119018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140683_aux.witness, PEqualNP.Outside.L_meta_140683_aux.basis, by decide, ?_⟩
  decide +kernel
