import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141859_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141859_aux

theorem PEqualNP.Outside.L_meta_141859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958917499977708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141859_aux.witness, PEqualNP.Outside.L_meta_141859_aux.basis, by decide, ?_⟩
  decide +kernel
