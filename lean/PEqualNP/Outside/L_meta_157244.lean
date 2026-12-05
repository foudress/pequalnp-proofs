import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157244_aux

theorem PEqualNP.Outside.L_meta_157244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726411456589743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157244_aux.witness, PEqualNP.Outside.L_meta_157244_aux.basis, by decide, ?_⟩
  decide +kernel
