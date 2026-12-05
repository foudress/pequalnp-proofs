import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144255_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144255_aux

theorem PEqualNP.Outside.L_meta_144255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070756761600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144255_aux.witness, PEqualNP.Outside.L_meta_144255_aux.basis, by decide, ?_⟩
  decide +kernel
