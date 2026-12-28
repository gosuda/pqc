package audit

import (
	"maps"

	"golang.org/x/tools/go/ssa"
)

type relKeyKind uint8

const (
	relVal relKeyKind = iota
	relLen
	relCap
)

type relKey struct {
	val  ssa.Value
	kind relKeyKind
}

type relEdge struct {
	lhs relKey
	rhs relKey
}

type nodeDist struct {
	key  relKey
	dist int64
}

// relTable stores bounded difference constraints lhs - rhs <= bound.
type relTable struct {
	edges map[relEdge]int64
}

func newRelTable() relTable {
	return relTable{edges: make(map[relEdge]int64)}
}

func (r relTable) clone() relTable {
	cp := make(map[relEdge]int64, len(r.edges))
	maps.Copy(cp, r.edges)
	return relTable{edges: cp}
}

func (r *relTable) addDiff(lhs, rhs relKey, bound int64) {
	if lhs.val == nil || rhs.val == nil || lhs == rhs {
		return
	}
	if r.edges == nil {
		r.edges = make(map[relEdge]int64)
	}
	key := relEdge{lhs: lhs, rhs: rhs}
	if prev, ok := r.edges[key]; !ok || bound < prev {
		r.edges[key] = bound
	}
}

func (r *relTable) addEq(a, b relKey, offset int64) {
	// a - b == offset  <=>  a - b <= offset && b - a <= -offset
	r.addDiff(a, b, offset)
	if neg, ok := safeSubInt64(0, offset); ok {
		r.addDiff(b, a, neg)
	}
}

func (r relTable) join(other relTable) relTable {
	res := newRelTable()
	for k, v1 := range r.edges {
		if v2, ok := other.edges[k]; ok {
			res.edges[k] = max(v1, v2)
		}
	}
	return res
}

func (r relTable) equal(other relTable) bool {
	if len(r.edges) != len(other.edges) {
		return false
	}
	for k, v := range r.edges {
		if ov, ok := other.edges[k]; !ok || ov != v {
			return false
		}
	}
	return true
}

// queryDiff checks if lhs - rhs <= maxDiff holds via bounded BFS over the difference graph.
func (r relTable) queryDiff(lhs, rhs relKey) (int64, bool) {
	if lhs.val == nil || rhs.val == nil {
		return 0, false
	}
	if lhs == rhs {
		return 0, true
	}
	if d, ok := r.edges[relEdge{lhs: lhs, rhs: rhs}]; ok {
		return d, true
	}
	if lhs.val == rhs.val && lhs.kind == relLen && rhs.kind == relCap {
		return 0, true
	}
	return r.bfsDiff(lhs, rhs)
}

func (r relTable) bfsDiff(src, dst relKey) (int64, bool) {
	best := map[relKey]int64{src: 0}
	frontier := []nodeDist{{key: src, dist: 0}}
	for range 5 {
		var next []nodeDist
		for _, cur := range frontier {
			next = r.expandNode(cur, best, next)
		}
		if len(next) == 0 {
			break
		}
		frontier = next
	}
	d, ok := best[dst]
	return d, ok
}

func (r relTable) expandNode(cur nodeDist, best map[relKey]int64, next []nodeDist) []nodeDist {
	if cur.key.kind == relLen {
		capKey := relKey{val: cur.key.val, kind: relCap}
		if prev, ok := best[capKey]; !ok || cur.dist < prev {
			best[capKey] = cur.dist
			next = append(next, nodeDist{key: capKey, dist: cur.dist})
		}
	}
	for e, w := range r.edges {
		if e.lhs != cur.key {
			continue
		}
		nd, ok := safeAddInt64(cur.dist, w)
		if !ok {
			continue
		}
		if prev, exists := best[e.rhs]; !exists || nd < prev {
			best[e.rhs] = nd
			next = append(next, nodeDist{key: e.rhs, dist: nd})
		}
	}
	return next
}
