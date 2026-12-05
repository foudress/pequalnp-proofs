import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149067_aux

theorem PEqualNP.Outside.L_meta_149067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388627364327424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149067_aux.witness, PEqualNP.Outside.L_meta_149067_aux.basis, by decide, ?_⟩
  decide +kernel
