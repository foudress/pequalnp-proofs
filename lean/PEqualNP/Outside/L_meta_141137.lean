import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141137_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141137_aux

theorem PEqualNP.Outside.L_meta_141137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027742912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141137_aux.witness, PEqualNP.Outside.L_meta_141137_aux.basis, by decide, ?_⟩
  decide +kernel
