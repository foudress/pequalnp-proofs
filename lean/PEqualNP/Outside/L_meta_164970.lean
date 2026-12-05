import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164970_aux

theorem PEqualNP.Outside.L_meta_164970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738211062479360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164970_aux.witness, PEqualNP.Outside.L_meta_164970_aux.basis, by decide, ?_⟩
  decide +kernel
