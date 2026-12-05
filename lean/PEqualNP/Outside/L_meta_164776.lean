import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164776_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164776_aux

theorem PEqualNP.Outside.L_meta_164776 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474976706800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164776_aux.witness, PEqualNP.Outside.L_meta_164776_aux.basis, by decide, ?_⟩
  decide +kernel
