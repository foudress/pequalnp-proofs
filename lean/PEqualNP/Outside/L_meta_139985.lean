import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139985_aux

theorem PEqualNP.Outside.L_meta_139985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070573677550239744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139985_aux.witness, PEqualNP.Outside.L_meta_139985_aux.basis, by decide, ?_⟩
  decide +kernel
