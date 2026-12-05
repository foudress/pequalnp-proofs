import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141686_aux

theorem PEqualNP.Outside.L_meta_141686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018216270823168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141686_aux.witness, PEqualNP.Outside.L_meta_141686_aux.basis, by decide, ?_⟩
  decide +kernel
