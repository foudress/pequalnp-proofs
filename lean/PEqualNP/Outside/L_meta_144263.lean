import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144263_aux

theorem PEqualNP.Outside.L_meta_144263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144411022888621381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144263_aux.witness, PEqualNP.Outside.L_meta_144263_aux.basis, by decide, ?_⟩
  decide +kernel
