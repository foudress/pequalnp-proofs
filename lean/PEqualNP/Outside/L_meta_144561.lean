import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144561_aux

theorem PEqualNP.Outside.L_meta_144561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009285020160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144561_aux.witness, PEqualNP.Outside.L_meta_144561_aux.basis, by decide, ?_⟩
  decide +kernel
