import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144108_aux

theorem PEqualNP.Outside.L_meta_144108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263725021759675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144108_aux.witness, PEqualNP.Outside.L_meta_144108_aux.basis, by decide, ?_⟩
  decide +kernel
