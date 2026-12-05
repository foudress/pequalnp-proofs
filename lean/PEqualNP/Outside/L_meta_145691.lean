import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145691_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145691_aux

theorem PEqualNP.Outside.L_meta_145691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757390843673888968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145691_aux.witness, PEqualNP.Outside.L_meta_145691_aux.basis, by decide, ?_⟩
  decide +kernel
