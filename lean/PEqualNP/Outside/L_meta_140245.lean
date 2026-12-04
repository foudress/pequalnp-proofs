import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140245_aux

theorem PEqualNP.Outside.L_meta_140245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446689987186379980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140245_aux.witness, PEqualNP.Outside.L_meta_140245_aux.basis, by decide, ?_⟩
  decide +kernel
